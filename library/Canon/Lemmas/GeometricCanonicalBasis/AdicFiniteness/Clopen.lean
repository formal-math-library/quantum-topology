import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Lattice
import Canon.Lemmas.GeometricCanonicalBasis.OpenCover
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Open and closed subsets in the pro-étale site

Sections of a sheaf over an object of the pro-étale site of a scheme are pairs of a section over an
open and closed subset and a section over its complement. The characteristic function of an open and
closed subset is an idempotent function.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {S : Scheme.{u}} {U : S.ProEt} {W : U.left.Opens} (hW : IsClosed (W : Set U.left))

/-- The complement of an open and closed subset. -/
def closedCompl : U.left.Opens := ⟨(W : Set U.left)ᶜ, hW.isOpen_compl⟩

variable {F : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (hF : Presheaf.IsSheaf (Scheme.ProEt.topology S) F)

include hF in
/-- A section of a sheaf is given by its restrictions to an open and closed subset and to the
complement of this subset. -/
theorem existsUnique_map_eq_of_isClosed (a : F.obj (op (proEtOpen U W)))
    (b : F.obj (op (proEtOpen U (closedCompl hW)))) :
    ∃! s : F.obj (op U), F.map (proEtOpenι U W).op s = a ∧
      F.map (proEtOpenι U (closedCompl hW)).op s = b := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ F (forget AddCommGrpCat)).1 hF)
  let T (i : Bool) : U.left.Opens := bif i then W else closedCompl hW
  have hT : Sieve.generate (.ofArrows (fun i ↦ proEtOpen U (T i)) fun i ↦ proEtOpenι U (T i)) ∈
      Scheme.ProEt.topology S U := by
    refine mem_topology_of_opens T (fun v ↦ ?_) _ fun i ↦
      Sieve.le_generate _ _ _ (Presieve.ofArrows.mk i)
    by_cases hv : v ∈ W
    exacts [⟨true, hv⟩, ⟨false, hv⟩]
  have h₁ := (Presieve.isSheafFor_arrows_iff _ _).1 (h.isSheafFor _ hT)
    (Bool.rec b a : ∀ i, F.obj (op (proEtOpen U (T i)))) fun i j Z f g hfg ↦ ?_
  · exact (existsUnique_congr fun s ↦ by rw [Bool.forall_bool, and_comm]; rfl).1 h₁
  · have hfg' : f.left ≫ (T i).ι = g.left ≫ (T j).ι := congr_arg (fun f ↦ f.left) hfg
    by_cases hij : i = j
    · subst hij
      have : Mono (proEtOpenι U (T i)).left := (inferInstance : Mono (T i).ι)
      rw [MorphismProperty.Over.Hom.ext ((cancel_mono (proEtOpenι U (T i)).left).1 hfg')]
    · have : IsEmpty Z.left := ⟨fun z ↦ by
        have h₁ : (f.left ≫ (T i).ι) z ∈ T i := (f.left z).2
        have h₂ : (g.left ≫ (T j).ι) z ∈ T j := (g.left z).2
        rw [hfg'] at h₁
        cases i <;> cases j
        exacts [hij rfl, h₁ h₂, h₂ h₁, hij rfl]⟩
      exact (h.isSeparated _ (Scheme.ProEt.bot_mem_topology Z)).ext fun _ _ hf ↦ hf.elim

include hF

/-- A section over an open and closed subset is extended by zero. -/
theorem exists_map_eq_of_isClosed (a : F.obj (op (proEtOpen U W))) : ∃ s : F.obj (op U),
    F.map (proEtOpenι U W).op s = a ∧ F.map (proEtOpenι U (closedCompl hW)).op s = 0 :=
  (existsUnique_map_eq_of_isClosed hW hF a 0).exists

/-- A section that vanishes on an open and closed subset and on its complement is zero. -/
theorem eq_zero_of_isClosed {s : F.obj (op U)} (h : F.map (proEtOpenι U W).op s = 0)
    (h' : F.map (proEtOpenι U (closedCompl hW)).op s = 0) : s = 0 :=
  (existsUnique_map_eq_of_isClosed hW hF 0 0).unique ⟨h, h'⟩ ⟨map_zero _, map_zero _⟩

omit hF

variable {ℓ : ℕ} [Fact ℓ.Prime] (O : Subring (PadicAlgCl ℓ))

include hW in
/-- The characteristic function of an open and closed subset. -/
theorem exists_isIdempotentElem_of_isClosed : ∃ e : subringSections O S (op U),
    IsIdempotentElem e ∧ (∀ x ∈ W, e.1.down.1 x = 1) ∧ ∀ x ∉ W, e.1.down.1 x = 0 := by
  classical
  let f := LocallyConstant.charFn (PadicAlgCl ℓ) ⟨hW, W.isOpen⟩
  have h₁ x (hx : x ∈ W) : f x = 1 := (LocallyConstant.charFn_eq_one _ x _).2 hx
  have h₀ x (hx : x ∉ W) : f x = 0 := (LocallyConstant.charFn_eq_zero _ x _).2 hx
  have hf x : f x = 0 ∨ f x = 1 := (em (x ∈ W)).symm.imp (h₀ x) (h₁ x)
  refine ⟨⟨⟨⟨f, fun x ↦ ⟨⊥, inferInstance, .of_forall fun y ↦ ?_⟩⟩⟩, fun x ↦ ?_⟩, ?_, h₁, h₀⟩
  · change f y ∈ _
    obtain h | h := hf y
    exacts [h ▸ zero_mem _, h ▸ one_mem _]
  · change f x ∈ O
    obtain h | h := hf x
    exacts [h ▸ zero_mem O, h ▸ one_mem O]
  · refine Subtype.ext (ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_)))
    change f x * f x = f x
    obtain h | h := hf x <;> simp [h]

end ComparisonTheorems.GeometricCanonicalBasis
