/-
The lemma of d and d^c makes maps of double complexes strict.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Levels

/-!
# Strictness from a second differential

On the differential forms of a compact Kähler manifold there is a second differential `c = d^c`,
which anticommutes with `d`, such that a form `c y` or `d y` with `d c y = 0` is `d w` for some `w`
in the image of `c`.  The maps from the kernel of `c` to all forms and to the cohomology of `c`,
where `d` acts as zero, are then quasi-isomorphisms.  Therefore the maps of double complexes of this
kind are strict.

## Main definitions

* `FurtherNotions.WeightFiltration.IsDdc d c`: the lemma of `d` and `c`.
* `FurtherNotions.WeightFiltration.DoubleComplex.Ddc K`: the second differentials of a double complex.
* `FurtherNotions.WeightFiltration.CochainLevels.ddc`: the one of a semi-cosimplicial cochain complex.

## Main results

* `FurtherNotions.WeightFiltration.DoubleComplex.Ddc.isStrict`: maps that commute with the second
  differentials are strict.
-/

open FilteredCohomology (coboundaries)

namespace FurtherNotions.WeightFiltration

universe u v v' w

variable {k : Type u} [CommRing k]

section

variable {X : ℕ → Type v} [∀ q, AddCommGroup (X q)] [∀ q, Module k (X q)]

/-- The **lemma of `d` and `c`**: the two differentials anticommute, and if `d c y = 0`, both `c y`
and `d y` are `d w` for some `w` in the image of `c`. -/
structure IsDdc (d c : ∀ q, X q →ₗ[k] X (q + 1)) : Prop where
  c_c : ∀ q x, c (q + 1) (c q x) = 0
  d_c : ∀ q x, d (q + 1) (c q x) = -c (q + 1) (d q x)
  exists_eq_c : ∀ q y, d (q + 1) (c q y) = 0 → ∃ w ∈ coboundaries c q, d q w = c q y
  exists_eq_d : ∀ q y, d (q + 1) (c q y) = 0 → ∃ w ∈ coboundaries c q, d q w = d q y

/-- The coboundaries of the second differential are cocycles of it. -/
theorem IsDdc.coboundaries_le_ker {d c : ∀ q, X q →ₗ[k] X (q + 1)} (h : IsDdc d c) (q : ℕ) :
    coboundaries c q ≤ LinearMap.ker (c q) := by
  intro x hx
  rcases q with _ | q
  · rw [mem_coboundaries_zero.1 hx]
    exact zero_mem _
  · obtain ⟨y, rfl⟩ := hx
    exact h.c_c q y

end

/-- The lemma of `d` and `c` for a product. -/
theorem IsDdc.pi {ι : Type w} {X : ι → ℕ → Type v} [∀ i q, AddCommGroup (X i q)]
    [∀ i q, Module k (X i q)] {d c : ∀ i q, X i q →ₗ[k] X i (q + 1)} (h : ∀ i, IsDdc (d i) (c i)) :
    IsDdc (X := fun q => ∀ i, X i q) (fun q => LinearMap.piMap fun i => d i q)
      fun q => LinearMap.piMap fun i => c i q where
  c_c q x := funext fun i => (h i).c_c q (x i)
  d_c q x := funext fun i => (h i).d_c q (x i)
  exists_eq_c q y hy := by
    choose w hw hwy using fun i => (h i).exists_eq_c q (y i) (congrFun hy i)
    exact ⟨w, mem_coboundaries_pi.2 hw, funext hwy⟩
  exists_eq_d q y hy := by
    choose w hw hwy using fun i => (h i).exists_eq_d q (y i) (congrFun hy i)
    exact ⟨w, mem_coboundaries_pi.2 hw, funext hwy⟩

namespace DoubleComplex

variable {K : DoubleComplex.{u, v} k} {L : DoubleComplex.{u, v'} k}

variable (K) in
/-- A **second vertical differential** of a double complex that satisfies the lemma of `d` and
`c`. -/
structure Ddc where
  /-- The second differential. -/
  c : ∀ p q, K.X p q →ₗ[k] K.X p (q + 1)
  isDdc : ∀ p, IsDdc (K.d p) (c p)
  c_δ : ∀ p q x, c (p + 1) q (K.δ p q x) = K.δ p (q + 1) (c p q x)

namespace Ddc

/-- The double complex of the kernels of the second differential. -/
def ker (C : K.Ddc) : DoubleComplex.{u, v} k where
  X p q := LinearMap.ker (C.c p q)
  d p q := (K.d p q).restrict fun x hx => by
    have := (C.isDdc p).d_c q x
    rw [LinearMap.mem_ker.1 hx, map_zero] at this
    exact neg_eq_zero.1 this.symm
  δ p q := (K.δ p q).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [C.c_δ, hx, map_zero]
  d_d p q x := Subtype.ext (K.d_d p q x)
  δ_δ p q x := Subtype.ext (K.δ_δ p q x)
  δ_d p q x := Subtype.ext (K.δ_d p q x)

/-- The inclusion of the kernels of the second differential. -/
def incl (C : K.Ddc) : Hom C.ker K where
  f p q := (LinearMap.ker (C.c p q)).subtype
  f_d _ _ _ := rfl
  f_δ _ _ _ := rfl

/-- The inclusion of the kernels is a quasi-isomorphism on the columns. -/
theorem isQuasiIso_incl (C : K.Ddc) : C.incl.IsQuasiIso := fun p =>
  { mem_coboundaries := by
      rintro q x - hx
      rcases q with _ | q
      · exact Subtype.ext hx
      · obtain ⟨y, hy⟩ := hx
        obtain ⟨w, hw, hwy⟩ := (C.isDdc p).exists_eq_d q y <| by
          rw [(C.isDdc p).d_c, hy]
          exact neg_eq_zero.2 x.2
        exact ⟨⟨w, (C.isDdc p).coboundaries_le_ker q hw⟩, Subtype.ext (hwy.trans hy)⟩
    exists_lift := by
      intro q y hy
      obtain ⟨w, hw, hwy⟩ := (C.isDdc p).exists_eq_c q y <| by
        rw [(C.isDdc p).d_c, hy, map_zero, neg_zero]
      rcases q with _ | q
      · rw [mem_coboundaries_zero.1 hw, map_zero] at hwy
        refine ⟨⟨y, hwy.symm⟩, Subtype.ext hy, ?_⟩
        exact sub_self y
      · obtain ⟨z, rfl⟩ := hw
        refine ⟨⟨y + K.d p q z, ?_⟩, Subtype.ext ?_, -z, ?_⟩
        · rw [LinearMap.mem_ker, map_add, ← hwy, (C.isDdc p).d_c, neg_add_cancel]
        · change K.d p (q + 1) (y + K.d p q z) = 0
          rw [map_add, hy, K.d_d, add_zero]
        · change _ = y - (y + K.d p q z)
          rw [map_neg, sub_add_cancel_left] }

/-- The double complex of the cohomology of the second differential; its vertical differential is
zero. -/
def cohomology (C : K.Ddc) : DoubleComplex.{u, v} k where
  X p q := LinearMap.ker (C.c p q) ⧸
    (FilteredCohomology.coboundaries (C.c p) q).submoduleOf (LinearMap.ker (C.c p q))
  d _ _ := 0
  δ p q := Submodule.mapQ _ _ (C.ker.δ p q) fun _ hx =>
    map_mem_coboundaries (f := K.δ p) (fun q x => (C.c_δ p q x).symm) hx
  d_d _ _ _ := rfl
  δ_δ p q x := by
    induction x using Submodule.Quotient.induction_on with | _ x
    exact congrArg Submodule.Quotient.mk (C.ker.δ_δ p q x)
  δ_d _ _ _ := map_zero _

/-- The projection from the kernels of the second differential to its cohomology. -/
def proj (C : K.Ddc) : Hom C.ker C.cohomology where
  f p q := Submodule.mkQ _
  f_d p q x := by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    obtain ⟨w, hw, hwx⟩ := (C.isDdc p).exists_eq_d q x.1 <| by rw [x.2, map_zero]
    change K.d p q x.1 ∈ FilteredCohomology.coboundaries (C.c p) (q + 1)
    rw [← hwx]
    rcases q with _ | q
    · rw [mem_coboundaries_zero.1 hw, map_zero]
      exact zero_mem _
    · obtain ⟨z, rfl⟩ := hw
      exact ⟨-K.d p q z, by rw [map_neg, (C.isDdc p).d_c]⟩
  f_δ _ _ _ := rfl

/-- The projection to the cohomology of the second differential is a quasi-isomorphism on the
columns. -/
theorem isQuasiIso_proj (C : K.Ddc) : C.proj.IsQuasiIso := fun p =>
  { mem_coboundaries := by
      rintro q x hx hx'
      replace hx' : x.1 ∈ FilteredCohomology.coboundaries (C.c p) q := by
        refine (Submodule.Quotient.mk_eq_zero
          ((FilteredCohomology.coboundaries (C.c p) q).submoduleOf (LinearMap.ker (C.c p q)))).1 ?_
        rcases q with _ | q
        · exact hx'
        · obtain ⟨_, h⟩ := hx'
          exact h.symm
      rcases q with _ | q
      · exact Subtype.ext hx'
      · obtain ⟨y, hy⟩ := hx'
        obtain ⟨w, hw, hwy⟩ := (C.isDdc p).exists_eq_c q y <| by
          rw [hy]
          exact congrArg Subtype.val hx
        exact ⟨⟨w, (C.isDdc p).coboundaries_le_ker q hw⟩, Subtype.ext (hwy.trans hy)⟩
    exists_lift := by
      intro q y _
      induction y using Submodule.Quotient.induction_on with | _ x
      obtain ⟨w, hw, hwx⟩ := (C.isDdc p).exists_eq_d q x <| by rw [x.2, map_zero]
      let w' : LinearMap.ker (C.c p q) := ⟨w, (C.isDdc p).coboundaries_le_ker q hw⟩
      refine ⟨x - w', Subtype.ext ?_, ?_⟩
      · change K.d p q (x.1 - w) = 0
        rw [map_sub, hwx, sub_self]
      · have h (z : C.cohomology.X p q) (hz : z = 0) :
            z ∈ FilteredCohomology.coboundaries (C.cohomology.d p) q :=
          hz ▸ zero_mem _
        refine h _ (sub_eq_zero.2 ((Submodule.Quotient.eq _).2 ?_))
        rw [sub_sub_cancel]
        exact hw }

variable {C : K.Ddc} {C' : L.Ddc}

/-- A map of double complexes that commutes with the second differentials is strict. -/
theorem isStrict (f : Hom K L) (hf : ∀ p q x, f.f p (q + 1) (C.c p q x) = C'.c p q (f.f p q x))
    (n : ℕ) : f.IsStrict n := by
  let g : Hom C.ker C'.ker :=
    { f p q := (f.f p q).restrict fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [← hf, hx, map_zero]
      f_d p q x := Subtype.ext (f.f_d p q x.1)
      f_δ p q x := Subtype.ext (f.f_δ p q x.1) }
  let h : Hom C.cohomology C'.cohomology :=
    { f p q := Submodule.mapQ _ _ (g.f p q) fun _ hx => map_mem_coboundaries (hf p) hx
      f_d _ _ _ := map_zero _
      f_δ p q x := by
        induction x using Submodule.Quotient.induction_on with | _ x
        exact congrArg Submodule.Quotient.mk (g.f_δ p q x) }
  rw [← Hom.isStrict_iff_of_isQuasiIso (f := g) C.isQuasiIso_incl C'.isQuasiIso_incl
    fun _ _ _ => rfl, Hom.isStrict_iff_of_isQuasiIso (f' := h) C.isQuasiIso_proj C'.isQuasiIso_proj
    fun _ _ _ => rfl]
  exact Hom.isStrict_of_d_eq_zero (fun _ _ _ => rfl) (fun _ _ _ => rfl) h n

end Ddc

end DoubleComplex

namespace CochainLevels

variable {m : ℕ}

/-- Second differentials of the levels that commute with the face maps give one of the double
complex. -/
def ddc (K : CochainLevels.{u, v} k m) (c : ∀ p q, K.X p q →ₗ[k] K.X p (q + 1))
    (hc : ∀ p, IsDdc (K.d p) (c p))
    (hface : ∀ (p : ℕ) (hp : p + 1 < m) i q x,
      c _ q (K.face p hp i q x) = K.face p hp i (q + 1) (c _ q x)) : K.doubleComplex.Ddc where
  c p q := LinearMap.piMap fun h => c ⟨p, h.down⟩ q
  isDdc p := IsDdc.pi fun h : PLift (p < m) => hc ⟨p, h.down⟩
  c_δ p q x := funext fun h => by
    change c _ q (K.faceSum p h.down q _) = K.faceSum p h.down (q + 1) _
    simp only [faceSum_apply, map_sum, map_smul, hface]
    rfl

end CochainLevels

end FurtherNotions.WeightFiltration
