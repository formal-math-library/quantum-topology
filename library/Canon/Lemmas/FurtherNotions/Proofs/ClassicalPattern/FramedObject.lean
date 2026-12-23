/-
The functions on a power of a reductive group as an algebra in its representations.
-/
import Canon.Lemmas.FurtherNotions.Proofs.ClassicalPattern.Conjugation
import Canon.Lemmas.FurtherNotions.QuantumQuiver.RationalAlgebra

/-!
# The algebra `O(G ^ (2 g))` in `Rep(G)`

The functions on a power of a connected reductive group `G`, on which `G` acts by conjugation, form
a commutative algebra in `Rep(G)`.

## Main definitions and results

* `FurtherNotions.ClassicalPattern.entries`: the entries of a representation.
* `FurtherNotions.ClassicalPattern.framedObject`: the algebra `O(G ^ (2 g))`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup AffineGroup
open QuantumGroup.ReductiveDatum.envelopingAlgebra
open ChainFactorization ChainFactorization.ClassicalCharacterVariety ShortProofs.GoodLocus
open FurtherTheorems.PuncturedSurface

noncomputable section

namespace FurtherNotions.ClassicalPattern

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {g : ℕ}

section Span

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V}

variable (ρ) in
/-- The vectors in the images of objects of `Rep(G)`. -/
def IsRational (v : V) : Prop :=
  ∃ (X : ClassicalRep G ℂ) (f : X.V →ₗ[ℂ] V), Hopf.IsRepHom X.ρ ρ f ∧ v ∈ LinearMap.range f

/-- A representation spanned by the images of objects of `Rep(G)` is locally finite. -/
theorem exists_finite_of_span {s : Set V} (hs : Submodule.span ℂ s = ⊤)
    (h : ∀ v ∈ s, IsRational ρ v) (v : V) :
    ∃ N : Submodule ℂ V, v ∈ N ∧ Module.Finite ℂ N ∧ ∀ a, ∀ w ∈ N, ρ a w ∈ N := by
  have hv : v ∈ Submodule.span ℂ s := hs ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨X, f, hf, w, rfl⟩ := h v hv
    obtain ⟨N, hw, hN, hNρ⟩ := X.locallyFinite w
    refine ⟨N.map f, Submodule.mem_map_of_mem hw, inferInstance, ?_⟩
    rintro a _ ⟨u, hu, rfl⟩
    exact ⟨_, hNρ a u hu, hf.apply a u⟩
  | zero => exact ⟨⊥, zero_mem _, inferInstance, fun a w hw => by
      rw [(Submodule.mem_bot ℂ).1 hw, map_zero]; exact zero_mem _⟩
  | add v w _ _ hv hw =>
    obtain ⟨N, hv, hN, hNρ⟩ := hv
    obtain ⟨M, hw, hM, hMρ⟩ := hw
    refine ⟨N ⊔ M, Submodule.add_mem_sup hv hw, inferInstance, fun a u hu => ?_⟩
    obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    exact Submodule.add_mem_sup (hNρ a n hn) (hMρ a m hm)
  | smul c v _ hv =>
    obtain ⟨N, hv, hN⟩ := hv
    exact ⟨N, N.smul_mem c hv, hN⟩

/-- A representation spanned by the images of objects of `Rep(G)` is spanned by weight vectors. -/
theorem iSup_weightSpace_of_span {s : Set V} (hs : Submodule.span ℂ s = ⊤)
    (h : ∀ v ∈ s, IsRational ρ v) : ⨆ x : Λ, weightSpace G ℂ ρ x = ⊤ := by
  refine eq_top_iff.2 (hs.ge.trans (Submodule.span_le.2 fun v hv => ?_))
  obtain ⟨X, f, hf, w, rfl⟩ := h v hv
  have hle : (⨆ x, weightSpace G ℂ X.ρ x) ≤ (⨆ x : Λ, weightSpace G ℂ ρ x).comap f :=
    iSup_le fun x u hu => Submodule.mem_iSup_of_mem x <| mem_weightSpace.2 fun ν => by
      rw [← hf.apply, mem_weightSpace.1 hu ν, map_smul]
  exact hle (X.iSup_weightSpace ▸ Submodule.mem_top)

end Span

/-- The monomials in vectors that come from `Rep(G)` come from `Rep(G)`. -/
theorem isRational_of_mem_closure {A : Type} [Ring A] [Algebra ℂ A]
    {M : Bialgebra.ModuleAlgebra ℂ (G.envelopingAlgebra ℂ) A} {s : Set A}
    (h : ∀ a ∈ s, IsRational M.act a) {a : A} (ha : a ∈ Submonoid.closure s) :
    IsRational M.act a := by
  induction ha using Submonoid.closure_induction with
  | mem a ha => exact h a ha
  | one => exact ⟨ClassicalRep.trivial G ℂ, Algebra.linearMap ℂ A, isRepHom_linearMap M, (1 : ℂ),
      map_one (algebraMap ℂ A)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨X, f, hf, v, rfl⟩ := ha
    obtain ⟨Y, f', hf', w, rfl⟩ := hb
    exact ⟨ClassicalRep.tensorObj X Y, LinearMap.mul' ℂ A ∘ₗ TensorProduct.map f f',
      (isRepHom_mul' M).comp (hf.tensor hf'), v ⊗ₜ w, rfl⟩

section Entries

variable (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V]

/-- The entries of a representation, the functions `φ (x v)`. -/
def entries : Module.Dual ℂ V.V ⊗[ℂ] V.V →ₗ[ℂ] ClassicalFunctions G :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun φ v => ClassicalFunctions.coeff V v φ)
    (fun φ ψ v => functional_injective G (LinearMap.ext fun a => by rw [map_add]; rfl))
    (fun c φ v => functional_injective G (LinearMap.ext fun a => by rw [map_smul]; rfl))
    (fun φ v w => functional_injective G (LinearMap.ext fun a => by
      rw [map_add]
      exact (congrArg φ (map_add (V.ρ a) v w)).trans (map_add φ _ _)))
    fun c φ v => functional_injective G (LinearMap.ext fun a => by
      rw [map_smul]
      exact (congrArg φ (map_smul (V.ρ a) c v)).trans (map_smul φ _ _))

@[simp]
theorem entries_tmul (φ : Module.Dual ℂ V.V) (v : V.V) :
    entries V (φ ⊗ₜ v) = ClassicalFunctions.coeff V v φ :=
  rfl

/-- The functional of an entry. -/
theorem functional_coeff (v : V.V) (φ : Module.Dual ℂ V.V) (a : G.envelopingAlgebra ℂ) :
    functional G (ClassicalFunctions.coeff V v φ) a = φ (V.ρ a v) :=
  rfl

/-- Conjugation moves the vector and the functional of an entry. -/
theorem conjugation_entries (x : G.lieAlgebra ℂ) (t : Module.Dual ℂ V.V ⊗[ℂ] V.V) :
    conjugation G x (entries V t) =
      entries V (Hopf.tensorRep (Hopf.dualRep V.ρ) V.ρ (ι G ℂ x) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul φ v =>
    rw [Hopf.tensorRep_of_comul_eq (g := 1) _ _ (comul_ι G ℂ x), map_one, LinearMap.add_apply,
      TensorProduct.map_tmul, TensorProduct.map_tmul, map_add, entries_tmul, entries_tmul,
      entries_tmul]
    refine functional_injective G (LinearMap.ext fun a => ?_)
    refine (functional_conjugation G x _ a).trans ?_
    rw [map_add, LinearMap.add_apply, functional_coeff, functional_coeff, functional_coeff,
      Hopf.dualRep_apply_apply, antipode_ι]
    simp [sub_eq_add_neg, add_comm]

end Entries

variable (G g) in
/-- The group acts on the functions on its powers by conjugation, `(h f) x = f (h⁻¹ x h)`. -/
def conjugationAction : Bialgebra.ModuleAlgebra ℂ (G.envelopingAlgebra ℂ)
    (FramedRing (ClassicalFunctions G) g) :=
  derivationModuleAlgebra G ((framedDerivationHom (ClassicalFunctions G) g).comp (conjugation G))

variable (G g) in
/-- The points of `G` with values in the functions on `G ^ (2 g)` that conjugation moves as the
tautological ones. -/
def IsEquivariantPoint (P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)) :
    Prop :=
  ∀ x f, (conjugationAction G g).act (ι G ℂ x) (P.hom f) = P.hom (conjugation G x f)

/-- The tautological points are equivariant. -/
theorem isEquivariantPoint_universalPoint (i : Loops g) :
    IsEquivariantPoint G g (universalPoint (ClassicalFunctions G) g i) := fun x f =>
  (derivationAct_ι G _ x _).trans (framedDerivation_universalPoint _ i f)

/-- The inverse of an equivariant point is equivariant. -/
theorem IsEquivariantPoint.inv
    {P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)}
    (hP : IsEquivariantPoint G g P) : IsEquivariantPoint G g P⁻¹ := fun x f => by
  rw [Points.inv_hom_apply, Points.inv_hom_apply, hP]
  congr 1
  refine functional_injective G (LinearMap.ext fun a => ?_)
  have h (f : ClassicalFunctions G) (a : G.envelopingAlgebra ℂ) :
      functional G (HopfAlgebra.antipode ℂ f) a = functional G f (HopfAlgebra.antipode ℂ a) :=
    Hopf.DualSubalgebra.val_antipode (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) f a
  refine (functional_conjugation G x _ a).trans ?_
  rw [h, h]
  refine Eq.trans ?_ (functional_conjugation G x _ _).symm
  rw [map_sub, HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib,
    antipode_ι]
  congr 1
  noncomm_ring

/-- The entries of a representation at an equivariant point. -/
theorem IsEquivariantPoint.isRepHom
    {P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)}
    (hP : IsEquivariantPoint G g P) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] :
    Hopf.IsRepHom (Hopf.tensorRep (Hopf.dualRep V.ρ) V.ρ) (conjugationAction G g).act
      (P.hom.toLinearMap ∘ₗ entries V) := by
  refine Hopf.isRepHom_of_adjoin_eq_top (adjoin_range_ιLinear G ℂ) ?_
  rintro _ ⟨x, rfl⟩
  refine LinearMap.ext fun t => ?_
  exact ((hP x _).trans (congrArg P.hom (conjugation_entries V x t))).symm

variable (G g) in
/-- The products of entries of representations span the functions on `G ^ (2 g)`. -/
theorem exists_span_eq_top : ∃ s : Set (FramedRing (ClassicalFunctions G) g),
    Submodule.span ℂ s = ⊤ ∧ ∀ f ∈ s, IsRational (conjugationAction G g).act f := by
  let t := {f | IsRational (conjugationAction G g).act f}
  have ht : Algebra.adjoin ℂ t = ⊤ := framedRing_eq_top fun i f => by
    refine span_coeffAt ((Subalgebra.toSubmodule (Algebra.adjoin ℂ t)).comap
      (universalPoint (ClassicalFunctions G) g i).hom.toLinearMap) (fun M hM φ v => ?_) f
    let V := toClassicalRep G M hM
    have : Module.Finite ℂ V.V := inferInstanceAs (Module.Finite ℂ M.V)
    exact Algebra.subset_adjoin
      ⟨ClassicalRep.tensorObj (toClassicalRep G _ (isGroupRep_dual G M hM)) V, _,
        (isEquivariantPoint_universalPoint i).isRepHom V, φ ⊗ₜ v, rfl⟩
  refine ⟨Submonoid.closure t, ?_, fun f hf => isRational_of_mem_closure (fun _ h => h) hf⟩
  rw [← Algebra.adjoin_eq_span, ht, Algebra.top_toSubmodule]

variable (G g) in
/-- The functions on `G ^ (2 g)`, on which `G` acts by conjugation, as an object of `Rep(G)`. -/
def framedObject : ClassicalRep G ℂ :=
  rationalRep (conjugationAction G g)
    (let ⟨_, hs, h⟩ := exists_span_eq_top G g; exists_finite_of_span hs h)
    (let ⟨_, hs, h⟩ := exists_span_eq_top G g; iSup_weightSpace_of_span hs h)

/-- The functions on `G ^ (2 g)` form an algebra in `Rep(G)`. -/
instance : MonObj (framedObject G g) :=
  rationalMonObj _ _ _

instance : IsCommMonObj (framedObject G g) where
  mul_comm := ClassicalRep.hom_ext (TensorProduct.ext' fun a b =>
    mul_comm (G := FramedRing (ClassicalFunctions G) g) b a)

end FurtherNotions.ClassicalPattern

end
