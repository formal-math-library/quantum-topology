/-
Augmentations over the coefficients tell algebras apart.
-/
import Canon.Lemmas.NgDGA.IntegerTame
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Cylinder

/-!
# Augmentations and stable tame isomorphism

A map of a semifree algebra to a commutative algebra over the coefficients that vanishes on the
generators of positive degree and on all differentials is a map of the homology.  So stable tame
isomorphic algebras have such maps together, and if one of them has no generators of degree zero,
there is at most one.

## Main results

* `KnotContact.Windows.IsAugmentation.exists`: augmentations pass to stable tame isomorphic algebras.
* `KnotContact.Windows.IsAugmentation.eq`: uniqueness.
-/

noncomputable section

namespace KnotContact.Windows

open NgDGA

variable {R : Type*} [CommRing R] {X Y S : Type*} {deg : X → ℕ} {d : X → FreeAlgebra R X}
  {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y} [CommRing S] [Algebra R S]

/-- The map of algebras vanishes on the generators of positive degree and on the differentials of
all generators. -/
structure IsAugmentation (deg : X → ℕ) (d : X → FreeAlgebra R X) (g : FreeAlgebra R X →ₐ[R] S) :
    Prop where
  map_ι : ∀ x, deg x ≠ 0 → g (FreeAlgebra.ι R x) = 0
  map_d : ∀ x, g (d x) = 0

namespace IsAugmentation

variable {g g' : FreeAlgebra R X →ₐ[R] S}

theorem map_signedDer (h : IsAugmentation deg d g) (p : FreeAlgebra R X) :
    g (signedDer deg d p) = 0 := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simpa using h.map_d x
  | mul a b ha hb => simp [signedDer_mul, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- An augmentation is a map of the homology. -/
theorem exists_homology (h : IsAugmentation deg d g) :
    ∃ G : Homology deg d →ₐ[R] S, ∀ a, G (Homology.mk deg d a) = g a := by
  refine ⟨RingQuot.liftAlgHom R ⟨g.comp (cycles deg d).val, fun a b hab => ?_⟩, fun a =>
    RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _⟩
  obtain ⟨p, hp⟩ := hab
  have h1 := h.map_signedDer p
  rw [hp, map_sub, sub_eq_zero] at h1
  exact h1

end IsAugmentation

/-- A generator of degree zero is a cycle. -/
def IsSemifree.cycle (hd : IsSemifree deg d) (x : X) (hx : deg x = 0) : cycles deg d :=
  ⟨FreeAlgebra.ι R x, by
    change signedDer deg d (FreeAlgebra.ι R x) = 0
    rw [signedDer_ι, hd.eq_zero x hx]⟩

/-- **Augmentations pass to stable tame isomorphic algebras.** -/
theorem IsAugmentation.exists {g : FreeAlgebra R X →ₐ[R] S} (h : IsAugmentation deg d g)
    (hd : IsSemifree deg d) (hd' : IsSemifree deg' d') (hXY : IsStableTameIsomorphic deg d deg' d') :
    ∃ g' : FreeAlgebra R Y →ₐ[R] S, IsAugmentation deg' d' g' := by
  classical
  obtain ⟨G, -⟩ := h.exists_homology
  obtain ⟨φ, -⟩ := homologyEquiv_of_isStableTameIsomorphic hXY hd.mem_homog hd.eq_zero hd'.mem_homog
    hd'.eq_zero
  let ψ : cycles deg' d' →ₐ[R] S := (G.comp φ.symm.toAlgHom).comp (Homology.mk deg' d')
  let g' : FreeAlgebra R Y →ₐ[R] S := FreeAlgebra.lift R fun y =>
    if hy : deg' y = 0 then ψ (hd'.cycle y hy) else 0
  have h0 (w : List Y) (hw : (w.map deg').sum = 0) : ∃ a : cycles deg' d',
      (a : FreeAlgebra R Y) = (w.map (FreeAlgebra.ι R)).prod ∧
        g' (w.map (FreeAlgebra.ι R)).prod = ψ a := by
    induction w with
    | nil => exact ⟨1, by simp, by simp⟩
    | cons y w ih =>
      rw [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hw
      obtain ⟨a, ha, ha'⟩ := ih hw.2
      refine ⟨hd'.cycle y hw.1 * a, by simp [ha, IsSemifree.cycle], ?_⟩
      rw [List.map_cons, List.prod_cons, map_mul, ha', map_mul]
      simp [g', hw.1]
  have h1 {p : FreeAlgebra R Y} (hp : p ∈ homog R deg' 0) : ∃ a : cycles deg' d',
      (a : FreeAlgebra R Y) = p ∧ g' p = ψ a := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact h0 w hw
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha, ha'⟩ := ha
      obtain ⟨b', hb, hb'⟩ := hb
      exact ⟨a' + b', by simp [ha, hb], by simp [ha', hb']⟩
    | smul r a _ ha =>
      obtain ⟨a', ha, ha'⟩ := ha
      exact ⟨r • a', by simp [ha], by simp [ha']⟩
  have h2 {p : FreeAlgebra R Y} {k : ℕ} (hk : k ≠ 0) (hp : p ∈ homog R deg' k) : g' p = 0 := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨y, hy, hy'⟩ : ∃ y ∈ w, deg' y ≠ 0 := by
        by_contra! hc
        exact hk (hw.symm.trans (List.sum_eq_zero (by simpa using hc)))
      rw [map_list_prod, List.map_map]
      exact List.prod_eq_zero (List.mem_map.2 ⟨y, hy, by simp [g', hy']⟩)
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => simp [ha]
  refine ⟨g', fun y hy => by simp [g', hy], fun y => ?_⟩
  by_cases h3 : deg' y - 1 = 0
  · obtain ⟨a, ha, ha'⟩ := h1 (h3 ▸ hd'.mem_homog y)
    have h4 : Homology.mk deg' d' a = Homology.mk deg' d' 0 :=
      RingQuot.mkAlgHom_rel R ⟨FreeAlgebra.ι R y, by simp [ha]⟩
    rw [ha']
    simp [ψ, h4]
  · exact h2 h3 (hd'.mem_homog y)

/-- **Unique augmentations.** If an algebra is stable tame isomorphic to one without generators of
degree zero, then its augmentations over a commutative algebra are equal. -/
theorem IsAugmentation.eq {g g' : FreeAlgebra R X →ₐ[R] S} (h : IsAugmentation deg d g)
    (h' : IsAugmentation deg d g') (hd : IsSemifree deg d) (hd' : IsSemifree deg' d')
    (hXY : IsStableTameIsomorphic deg d deg' d') (h0 : ∀ y, deg' y ≠ 0) : g = g' := by
  obtain ⟨G, hG⟩ := h.exists_homology
  obtain ⟨G', hG'⟩ := h'.exists_homology
  obtain ⟨φ, hφ⟩ := homologyEquiv_of_isStableTameIsomorphic hXY hd.mem_homog hd.eq_zero
    hd'.mem_homog hd'.eq_zero
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  change g (FreeAlgebra.ι R x) = g' (FreeAlgebra.ι R x)
  by_cases hx : deg x = 0
  · have h1 : φ (Homology.mk deg d (hd.cycle x hx)) ∈ homologyDegree deg' d' 0 := by
      rw [← hφ 0]
      exact ⟨_, ⟨hd.cycle x hx, hx ▸ ι_mem_homog deg x, rfl⟩, rfl⟩
    obtain ⟨a, ha, ha'⟩ := h1
    have h2 {p : FreeAlgebra R Y} (hp : p ∈ homog R deg' 0) : ∃ r, algebraMap R _ r = p := by
      induction hp using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w, hw, rfl⟩ := hx
        rcases w with - | ⟨y, w⟩
        · exact ⟨1, by simp⟩
        · rw [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hw
          exact absurd hw.1 (h0 y)
      | zero => exact ⟨0, map_zero _⟩
      | add a b _ _ ha hb =>
        obtain ⟨r, rfl⟩ := ha
        obtain ⟨s, rfl⟩ := hb
        exact ⟨r + s, map_add _ _ _⟩
      | smul r a _ ha =>
        obtain ⟨s, rfl⟩ := ha
        exact ⟨r * s, by rw [map_mul, Algebra.smul_def]⟩
    obtain ⟨r, hr⟩ := h2 ha
    have h3 : a = algebraMap R (cycles deg' d') r := Subtype.ext hr.symm
    have h4 : Homology.mk deg d (hd.cycle x hx) = algebraMap R _ r := by
      rw [← φ.symm_apply_apply (Homology.mk deg d (hd.cycle x hx)), ← ha', h3]
      simp
    have h5 := hG (hd.cycle x hx)
    have h6 := hG' (hd.cycle x hx)
    rw [h4, AlgHom.commutes] at h5 h6
    exact h5.symm.trans h6
  · rw [h.map_ι x hx, h'.map_ι x hx]

end KnotContact.Windows
