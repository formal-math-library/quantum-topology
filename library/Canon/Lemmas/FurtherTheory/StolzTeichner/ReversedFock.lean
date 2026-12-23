import Canon.FurtherTheory.StolzTeichner.FermionicTwist.FockModule
import Canon.Lemmas.FurtherTheory.StolzTeichner.AddClosed
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedDimension
import Canon.Lemmas.FurtherTheory.StolzTeichner.CollarClifford
import Canon.Lemmas.FurtherTheory.StolzTeichner.Families

/-!
# The Fock module of a bordism with a closed component

If a closed surface with one harmonic spinor is added to a bordism, then the Fock module gets the
opposite grading, and the spinors on the incoming collar act on it with the opposite sign.

## Main results

* `FurtherTheory.Bordism.IsFockModule.reversed`: the Fock module with the opposite grading.
-/

open TopologicalSpace Set Module

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S : CSManifold.{0}}

namespace ModuleSheaf

variable {A V W : ModuleSheaf S}

/-- A map to a family with the opposite grading, as one from such a family. -/
def Hom.ofReversed (L : Hom (.id S) V (reversed W)) : Hom (.id S) (reversed V) W where
  app := L.app
  continuous := L.continuous
  natural := L.natural
  app_smul := L.app_smul
  app_parity U x := (map_neg (L.app U) _).trans (neg_eq_iff_eq_neg.2 (L.app_parity U x))

/-- A map from a family with the opposite grading, as one to such a family. -/
def Hom.toReversed (L : Hom (.id S) (reversed V) W) : Hom (.id S) V (reversed W) where
  app := L.app
  continuous := L.continuous
  natural := L.natural
  app_smul := L.app_smul
  app_parity U x := (neg_eq_iff_eq_neg.1 ((map_neg (L.app U) _).symm.trans (L.app_parity U x)))

/-- A left action, on the families with the opposite gradings. -/
def Bilinear.reverseLeft (l : Bilinear A V W) : Bilinear A (reversed V) (reversed W) where
  app := l.app
  continuous := l.continuous
  natural := l.natural
  app_smul_left := l.app_smul_left
  app_smul_right_even := l.app_smul_right_even
  app_smul_right_odd := l.app_smul_right_odd
  app_parity U a x := (congrArg Neg.neg (l.app_parity U a x)).trans (map_neg _ _).symm

/-- A right action, on the families with the opposite gradings: odd elements act with the opposite
sign. -/
def Bilinear.reverseRight (r : Bilinear V A W) : Bilinear (reversed V) A (reversed W) where
  app U := (r.app U).compl₂ (A.parity U)
  continuous U := (r.continuous U).comp
    (continuous_fst.prodMk ((A.continuous_parity U).comp continuous_snd))
  natural h x a := (congrArg (r.app _ _) (A.restrict_parity h a).symm).trans (r.natural h _ _)
  app_smul_left U a x b := r.app_smul_left U a x _
  app_smul_right_even U a x b h := (congrArg (r.app U x) ((A.parity_smul U a b).trans
    (congrArg (· • A.parity U b) h))).trans (r.app_smul_right_even U a x _ h)
  app_smul_right_odd U a x b h := by
    have e : A.parity U (a • b) = -(a • A.parity U b) :=
      (A.parity_smul U a b).trans ((congrArg (· • A.parity U b) h).trans (neg_smul _ _))
    refine (congrArg (r.app U x) e).trans ((map_neg _ _).trans ?_)
    refine (congrArg Neg.neg (r.app_smul_right_odd U a x _ h)).trans ((smul_neg _ _).symm.trans ?_)
    exact congrArg (a • ·) ((LinearMap.map_neg₂ _ _ _).symm)
  app_parity U x a := (congrArg Neg.neg (r.app_parity U x _)).trans (LinearMap.map_neg₂ _ _ _).symm

variable {A₀ A₁ : ModuleSheaf S} {m₀ : Bilinear A₀ A₀ A₀} {e₀ : A₀.sections ⊤}
  {m₁ : Bilinear A₁ A₁ A₁} {e₁ : A₁.sections ⊤} {l : Bilinear A₁ V V} {r : Bilinear V A₀ V}

theorem IsBimodule.reversed (h : IsBimodule m₀ e₀ m₁ e₁ l r) (he : A₀.parity ⊤ e₀ = e₀) :
    IsBimodule m₀ e₀ m₁ e₁ l.reverseLeft r.reverseRight :=
  ⟨fun x => ⟨(h.1 x).1, (congrArg (r.app ⊤ x) he).trans (h.1 x).2⟩, h.2.1,
    fun x a b => (congrArg (r.app ⊤ x) (m₀.app_parity ⊤ a b)).trans (h.2.2.1 x _ _),
    fun a x _ => h.2.2.2 a x _⟩

end ModuleSheaf

namespace Bordism

variable {Y₀ Y₁ : Collar S} {B B' : Bordism Y₀ Y₁} {A₀ A₁ V : ModuleSheaf S}
  {m₀ : Bilinear A₀ A₀ A₀} {e₀ : A₀.sections ⊤} {j₀ : Y₀.core.oddFunctions ⊤ →ₗ[ℂ] A₀.sections ⊤}
  {m₁ : Bilinear A₁ A₁ A₁} {e₁ : A₁.sections ⊤} {j₁ : Y₁.core.oddFunctions ⊤ →ₗ[ℂ] A₁.sections ⊤}
  {l : Bilinear A₁ V V} {r : Bilinear V A₀ V} {k k' : ℕ}

/-- If two bordisms have the same boundary values, then the vacua of one of them are those of the
other in the bimodule with the opposite grading. -/
theorem IsVacuum.reversed (hB : ∀ a₁ a₀, B'.IsBoundaryValue a₁ a₀ → B.IsBoundaryValue a₁ a₀)
    (hj : ∀ a, A₀.parity ⊤ (j₀ a) = -j₀ a) (hk : (-1 : ℤ) ^ k' = -(-1) ^ k) {x : V.sections ⊤}
    (h : B.IsVacuum j₀ j₁ l r k x) : B'.IsVacuum j₀ j₁ l.reverseLeft r.reverseRight k' x := by
  refine ⟨?_, fun a₁ a₀ ha => (h.2 a₁ a₀ (hB _ _ ha)).trans ?_⟩
  · exact (congrArg Neg.neg h.1).trans ((neg_smul _ _).symm.trans (congrArg (· • x) hk.symm))
  · have e : r.reverseRight.app ⊤ x (j₀ a₀) = -r.app ⊤ x (j₀ a₀) :=
      (congrArg (r.app ⊤ x) (hj a₀)).trans (map_neg _ _)
    rw [hk]
    exact ((neg_smul _ _).trans ((smul_neg _ _).symm.trans (congrArg _ ((congrArg Neg.neg e).trans
      (neg_neg _))))).symm

/-- If two bordisms have the same boundary values and harmonic spinors of different parity on their
closed components, then their Fock modules differ by the grading. -/
theorem IsFockModule.reversed {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤}
    (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v)
    (hB : ∀ a₁ a₀, B'.IsBoundaryValue a₁ a₀ ↔ B.IsBoundaryValue a₁ a₀)
    (hk : finrank ℂ B'.closedSpinors = k') (hk' : (-1 : ℤ) ^ k' = -(-1) ^ k)
    (E : (B'.closedSpinors [⋀^Fin k']→ₗ[ℂ] ℂ) ≃ₗ[ℂ] (B.closedSpinors [⋀^Fin k]→ₗ[ℂ] ℂ)) :
    B'.IsFockModule (V := ModuleSheaf.reversed V) m₀ e₀ j₀ m₁ e₁ j₁ l.reverseLeft r.reverseRight
      (v ∘ₗ E.toLinearMap) := by
  obtain ⟨h₀, h₁, -, hlr, hv, hu⟩ := h
  have he := Bilinear.parity_one h₀.2.1.2.1
  have hj := h₀.2.1.2.2.2.1
  refine ⟨h₀, h₁, hk, hlr.reversed he, fun d => (hv (E d)).reversed (fun _ _ => (hB _ _).1) hj hk',
    fun {W} l' r' hW v' hv' => ?_⟩
  obtain ⟨L, ⟨hL₁, hL₂, hL₃⟩, hL⟩ := hu l'.reverseLeft r'.reverseRight (hW.reversed he)
    (v' ∘ₗ E.symm.toLinearMap) fun d => (hv' (E.symm d)).reversed (fun _ _ => (hB _ _).2) hj
      (by rw [hk', neg_neg])
  refine ⟨L.ofReversed, ⟨hL₁, fun x a => ?_, fun d => ?_⟩, fun L' hL' => ?_⟩
  · exact (hL₂ x _).trans (congrArg (r'.app ⊤ (L.app ⊤ x)) (A₀.parity_parity ⊤ a))
  · exact (hL₃ (E d)).trans (congrArg v' (E.symm_apply_apply d))
  · refine congrArg Hom.ofReversed (hL L'.toReversed ⟨hL'.1, fun x a => ?_, fun d => ?_⟩)
    · refine Eq.trans (congrArg (fun a => L'.app ⊤ (r.app ⊤ x a)) (A₀.parity_parity ⊤ a).symm) ?_
      exact hL'.2.1 x (A₀.parity ⊤ a)
    · exact (congrArg (fun d => L'.app ⊤ (v d)) (E.apply_symm_apply d).symm).trans
        (hL'.2.2 (E.symm d))

section AddClosed

variable (B) {X : EuclideanFamily S} (hX : IsProperMap X.proj) (hS : S.IsPoint)

include hS

/-- The closed spinors on the disjoint union of a bordism and a closed surface are those of the
bordism and the harmonic spinors on the surface. -/
theorem mem_closedSpinors_addClosed {a : (B.addClosed hX).surface.total.functions ⊤} :
    a ∈ (B.addClosed hX).closedSpinors ↔ (B.surface.inl X).map.pullback ⊤ a ∈ B.closedSpinors ∧
      (B.surface.inr X).map.pullback ⊤ a ∈ harmonicSpinors X ⊤ := by
  have h := B.surface.isUnion_disjointUnion X
  let i := (B.surface.inl X).map
  let M := (B.surface.disjointUnion X).total
  have hi := B.surface.isOpenEmbedding_inl X
  constructor
  · rintro ⟨ha, ha'⟩
    obtain ⟨h₁, h₂⟩ := (EuclideanFamily.mem_harmonicSpinors_disjointUnion_iff hS.1 hS.2.1).1 ha
    refine ⟨⟨h₁, fun U hU => ?_⟩, h₂⟩
    let V : Opens M.space := ⟨i '' U, hi.isOpenMap _ U.2⟩
    have hV : Disjoint (V : Set M.space) (B.addClosed hX).core := by
      rw [core_addClosed, disjoint_union_right]
      exact ⟨(disjoint_image_iff hi.injective).2 hU,
        (B.surface.disjoint_range X).mono_left (image_subset_range _ _)⟩
    have e := (i.pullback_restrict (le_top : V ≤ ⊤) a).symm.trans
      ((congrArg (i.pullback V) (ha' V hV)).trans (map_zero _))
    have hU : U ≤ Opens.comap i.toContinuousMap V := fun x hx => ⟨x, hx, rfl⟩
    exact (B.surface.total.restrict_restrict hU _ _).symm.trans
      ((congrArg (B.surface.total.restrict hU) e).trans (map_zero _))
  · rintro ⟨⟨h₁, h₁'⟩, h₂⟩
    refine ⟨(EuclideanFamily.mem_harmonicSpinors_disjointUnion_iff hS.1 hS.2.1).2 ⟨h₁, h₂⟩,
      fun (U : Opens M.space) hU => ?_⟩
    have hU := disjoint_union_right.1 (hU.mono_right (B.core_addClosed hX).superset)
    obtain ⟨O, hO⟩ := h.exists_left
    have hU' : U ≤ O := fun x hx => hO.isOpenEmbedding.2.le ((h.cover.ge (mem_univ x)).resolve_right
      (disjoint_left.1 hU.2 hx))
    refine (hO.bijective_pullback hU').1 ((i.pullback_restrict le_top a).trans
      (Eq.trans (h₁' (Opens.comap i.toContinuousMap U) ?_) (map_zero _).symm))
    exact disjoint_left.2 fun x hx hx' => disjoint_left.1 hU.1 hx ⟨x, hx', rfl⟩

/-- Their dimensions add up. -/
theorem finrank_closedSpinors_addClosed : finrank ℂ (B.addClosed hX).closedSpinors =
    finrank ℂ B.closedSpinors + finrank ℂ (harmonicSpinors X ⊤) := by
  let i := (B.surface.inl X).map
  let j := (B.surface.inr X).map
  have hu := fun f g => (B.surface.isUnion_disjointUnion X).existsUnique_function (f := f) (g := g)
    (Subsingleton.elim _ _)
  let f : (B.addClosed hX).closedSpinors →ₗ[ℂ] B.closedSpinors × harmonicSpinors X ⊤ :=
    { toFun := fun a => (⟨i.pullback ⊤ a.1, ((B.mem_closedSpinors_addClosed hX hS).1 a.2).1⟩,
        ⟨j.pullback ⊤ a.1, ((B.mem_closedSpinors_addClosed hX hS).1 a.2).2⟩)
      map_add' := fun a b => Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
      map_smul' := fun c a =>
        Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _)) }
  have hf : Function.Bijective f := by
    refine ⟨fun a b e => Subtype.ext ((hu _ _).unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩), fun a => ?_⟩
    · exact congrArg (fun p => B.surface.total.restrict le_rfl p.1.1) e.symm
    · exact congrArg (fun p => X.total.restrict le_rfl p.2.1) e.symm
    · obtain ⟨s, ⟨h₁, h₂⟩, -⟩ := hu a.1.1 a.2.1
      have h₁ : i.pullback ⊤ s = a.1.1 := (B.surface.total.restrict_refl _ _).symm.trans h₁
      have h₂ : j.pullback ⊤ s = a.2.1 := (X.total.restrict_refl _ _).symm.trans h₂
      exact ⟨⟨s, (B.mem_closedSpinors_addClosed hX hS).2 ⟨h₁ ▸ a.1.2, h₂ ▸ a.2.2⟩⟩,
        Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)⟩
  have := B.finiteDimensional_closedSpinors hS
  obtain ⟨_⟩ := hS.2.2
  have : CompactSpace X.total.space := ⟨by simpa using hX.isCompact_preimage isCompact_univ⟩
  have := finiteDimensional_harmonicSpinors (Y := X) hS.1 hS.2.1
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans finrank_prod

omit hS in
variable {B} in
/-- If closed surfaces with an odd number of harmonic spinors are added to a bordism, then its Fock
module gets the opposite grading, and odd elements act on it from the right with the opposite
sign. -/
theorem IsFockModule.addClosed {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤}
    (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) {n : ℕ} (hn : Odd n)
    (hXn : finrank ℂ (harmonicSpinors X ⊤) = n) (hk' : k + n = k') :
    ∃ v', (B.addClosed hX).IsFockModule (V := ModuleSheaf.reversed V) (k := k') m₀ e₀ j₀ m₁ e₁ j₁
      l.reverseLeft r.reverseRight v' ∧ range v' = range v := by
  subst hk'
  have hk : finrank ℂ (B.addClosed hX).closedSpinors = k + n := by
    rw [B.finrank_closedSpinors_addClosed hX h.1.1, h.2.2.1, hXn]
  have := B.finiteDimensional_closedSpinors h.1.1
  have := (B.addClosed hX).finiteDimensional_closedSpinors h.1.1
  let b := finBasisOfFinrankEq ℂ _ h.2.2.1
  let b' := finBasisOfFinrankEq ℂ _ hk
  let E : ((B.addClosed hX).closedSpinors [⋀^Fin (k + n)]→ₗ[ℂ] ℂ) ≃ₗ[ℂ]
      (B.closedSpinors [⋀^Fin k]→ₗ[ℂ] ℂ) :=
    { toFun := fun d => d b' • b.det
      map_add' := fun d d' => add_smul _ _ _
      map_smul' := fun c d => mul_smul _ _ _
      invFun := fun d => d b • b'.det
      left_inv := fun d => (congrArg (fun c => (d b' * c) • b'.det) b.det_self).trans
        (by rw [mul_one, ← d.eq_smul_basis_det b'])
      right_inv := fun d => (congrArg (fun c => (d b * c) • b.det) b'.det_self).trans
        (by rw [mul_one, ← d.eq_smul_basis_det b]) }
  exact ⟨_, h.reversed (fun _ _ => B.isBoundaryValue_addClosed_iff hX h.1.1.1 h.1.1.2.1) hk
    (by rw [pow_add, hn.neg_one_pow, mul_neg_one]) E, E.surjective.range_comp v⟩

end AddClosed

end Bordism

end FurtherTheory

end
