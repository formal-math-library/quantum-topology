/-
Lemmas only: complexes of free modules with isomorphic homology are homotopy equivalent.
-/
import Canon.Grid.Homology
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective

/-!
# Free complexes with isomorphic homology

Let `d` be an endomorphism of a module over a principal ideal domain that carries the piece `A m`
to the piece `A (m - e)`, where it squares to zero, the pieces being free of finite rank.  The
cycles are then summands of the pieces.  So isomorphisms of the homology of two such complexes in
every degree come from maps between the pieces that are inverse up to homotopy.

## Main definitions

* `FurtherNotions.SignedKnotFloer.IsComplex`: pieces that an endomorphism makes a complex.
* `FurtherNotions.SignedKnotFloer.Equivalence`: maps in both directions, inverse up to homotopy.

## Main results

* `FurtherNotions.SignedKnotFloer.Equivalence.nonempty_linearEquiv`: they give isomorphic homology.
* `FurtherNotions.SignedKnotFloer.nonempty_equivalence`: isomorphic homology gives them.
-/

open Function Grid

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {ι k V V' : Type*} [AddCommGroup ι] [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V']

/-- The endomorphism `d` makes the pieces `A` a complex: it lowers the degree by `e` and squares to
zero on them. -/
structure IsComplex (d : V →ₗ[k] V) (A : ι → Submodule k V) (e : ι) : Prop where
  map_mem : ∀ m m', m = m' + e → ∀ v ∈ A m, d v ∈ A m'
  sq : ∀ m, ∀ v ∈ A m, d (d v) = 0

/-- Maps between the pieces of two complexes, inverse to each other up to homotopy. -/
structure Equivalence (d : V →ₗ[k] V) (A : ι → Submodule k V) (d' : V' →ₗ[k] V')
    (A' : ι → Submodule k V') (e : ι) where
  toMap : ∀ m, A m →ₗ[k] A' m
  invMap : ∀ m, A' m →ₗ[k] A m
  htpy : ∀ m, A m →ₗ[k] A (m + e)
  htpy' : ∀ m, A' m →ₗ[k] A' (m + e)
  comm : ∀ m m', m = m' + e → ∀ (v : A m) (u : A m'), (u : V) = d v →
    (toMap m' u : V') = d' (toMap m v)
  comm' : ∀ m m', m = m' + e → ∀ (v : A' m) (u : A' m'), (u : V') = d' v →
    (invMap m' u : V) = d (invMap m v)
  sub_eq : ∀ m m', m = m' + e → ∀ (v : A m) (u : A m'), (u : V) = d v →
    (v : V) - invMap m (toMap m v) = d (htpy m v) + htpy m' u
  sub_eq' : ∀ m m', m = m' + e → ∀ (v : A' m) (u : A' m'), (u : V') = d' v →
    (v : V') - toMap m (invMap m v) = d' (htpy' m v) + htpy' m' u

variable {d : V →ₗ[k] V} {A : ι → Submodule k V} {d' : V' →ₗ[k] V'} {A' : ι → Submodule k V'}
  {e : ι}

/-- The class of a cycle vanishes exactly when it is a boundary. -/
theorem mk_eq_zero_iff {B C : Submodule k V} (z : ↥(LinearMap.ker d ⊓ B)) :
    (Submodule.Quotient.mk z : cyclesModBoundaries d B C) = 0 ↔ ∃ w ∈ C, d w = z := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
  rfl

namespace Equivalence

variable (E : Equivalence d A d' A' e)

/-- The maps in the other direction. -/
def symm : Equivalence d' A' d A e where
  toMap := E.invMap
  invMap := E.toMap
  htpy := E.htpy'
  htpy' := E.htpy
  comm := E.comm'
  comm' := E.comm
  sub_eq := E.sub_eq'
  sub_eq' := E.sub_eq

/-- The map on the cycles of one degree. -/
def cyclesMap (m : ι) : ↥(LinearMap.ker d ⊓ A m) →ₗ[k] ↥(LinearMap.ker d' ⊓ A' m) :=
  LinearMap.codRestrict _ ((A' m).subtype ∘ₗ E.toMap m ∘ₗ Submodule.inclusion inf_le_right)
    fun v => ⟨by
      have h := E.comm m (m - e) (sub_add_cancel m e).symm (Submodule.inclusion inf_le_right v) 0
        (LinearMap.mem_ker.1 v.2.1).symm
      rw [map_zero] at h
      exact LinearMap.mem_ker.2 h.symm, Subtype.property _⟩

/-- The map in homology. -/
def homologyMap (m : ι) : cyclesModBoundaries d (A m) (A (m + e)) →ₗ[k]
    cyclesModBoundaries d' (A' m) (A' (m + e)) :=
  Submodule.mapQ _ _ (E.cyclesMap m) fun z hz => by
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hz)
    exact Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨E.toMap (m + e) ⟨w, hw⟩, Subtype.property _,
        (E.comm (m + e) m rfl ⟨w, hw⟩ (Submodule.inclusion inf_le_right z) hwz.symm).symm⟩))

/-- Going there and back is the identity in homology. -/
theorem symm_homologyMap_homologyMap (m : ι) (q : cyclesModBoundaries d (A m) (A (m + e))) :
    E.symm.homologyMap m (E.homologyMap m q) = q := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  refine Submodule.mem_comap.2 (Submodule.mem_map.2
    ⟨E.htpy m (Submodule.inclusion inf_le_right z), Subtype.property _, ?_⟩)
  have h := E.sub_eq m (m - e) (sub_add_cancel m e).symm (Submodule.inclusion inf_le_right z) 0
    (LinearMap.mem_ker.1 z.2.1).symm
  rw [map_zero, Submodule.coe_zero, add_zero] at h
  exact h.symm

/-- **Maps that are inverse up to homotopy** give isomorphic homology. -/
theorem nonempty_linearEquiv (E : Equivalence d A d' A' e) (m : ι) :
    Nonempty (cyclesModBoundaries d (A m) (A (m + e)) ≃ₗ[k]
      cyclesModBoundaries d' (A' m) (A' (m + e))) :=
  ⟨LinearEquiv.ofLinearMap (E.homologyMap m) (E.symm.homologyMap m)
    (LinearMap.ext (E.symm.symm_homologyMap_homologyMap m))
    (LinearMap.ext (E.symm_homologyMap_homologyMap m))⟩

end Equivalence

section Split

/-- Families of maps between submodules agree on equal elements in equal degrees. -/
theorem coe_apply_congr {κ : Type*} {B : κ → Submodule k V} {C : κ → Submodule k V'}
    (T : ∀ m, B m →ₗ[k] C m) {i j : κ} (h : i = j) {x : B i} {y : B j} (hxy : (x : V) = y) :
    (T i x : V') = T j y := by
  subst h
  exact congrArg _ (congrArg _ (Subtype.ext hxy))

/-- The differential as a map from a piece to the cycles below. -/
def toCycles (hd : IsComplex d A e) (m : ι) : A m →ₗ[k] ↥(LinearMap.ker d ⊓ A (m - e)) :=
  LinearMap.codRestrict _ (d ∘ₗ (A m).subtype) fun v =>
    ⟨LinearMap.mem_ker.2 (hd.sq m v v.2), hd.map_mem m _ (sub_add_cancel m e).symm v v.2⟩

/-- The part of an element of a piece that is a cycle, for a section `s` of the differential. -/
def cyclePart {s : ∀ m, ↥((A m).map d) →ₗ[k] A m} (hs : ∀ m b, d (s m b) = b) (m : ι) :
    A m →ₗ[k] ↥(LinearMap.ker d ⊓ A m) :=
  LinearMap.codRestrict _ ((A m).subtype ∘ₗ (LinearMap.id - s m ∘ₗ d.submoduleMap (A m)))
    fun v => ⟨by
      have h : d (s m (d.submoduleMap (A m) v)) = d v := hs m _
      simp [h], Subtype.property _⟩

variable {s : ∀ m, ↥((A m).map d) →ₗ[k] A m} (hs : ∀ m b, d (s m b) = b)
  {s' : ∀ m, ↥((A' m).map d') →ₗ[k] A' m} (hs' : ∀ m b, d' (s' m b) = b)

omit [AddCommGroup ι] in
/-- An element of a piece is the sum of its part that is a cycle and a value of the section. -/
theorem cyclePart_add (m : ι) (v : A m) :
    (cyclePart hs m v : V) + s m (d.submoduleMap (A m) v) = v :=
  sub_add_cancel _ _

omit [AddCommGroup ι] in
/-- A cycle is its own part. -/
theorem cyclePart_eq_self {m : ι} {v : A m} (hv : d v = 0) : (cyclePart hs m v : V) = v := by
  have h : d.submoduleMap (A m) v = 0 := Subtype.ext hv
  have := cyclePart_add hs m v
  rwa [h, map_zero, Submodule.coe_zero, add_zero] at this

variable (hd : IsComplex d A e) (hd' : IsComplex d' A' e)

/-- Maps of the cycles of all degrees that carry boundaries to boundaries, extended to the
pieces. -/
def extend (F : ∀ m, ↥(LinearMap.ker d ⊓ A m) →ₗ[k] ↥(LinearMap.ker d' ⊓ A' m))
    (hF : ∀ m m', m = m' + e → ∀ z : ↥(LinearMap.ker d ⊓ A m'), (z : V) ∈ (A m).map d →
      (F m' z : V') ∈ (A' m).map d')
    (m : ι) : A m →ₗ[k] A' m :=
  Submodule.inclusion inf_le_right ∘ₗ F m ∘ₗ cyclePart hs m +
    s' m ∘ₗ LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ F (m - e) ∘ₗ toCycles hd m) fun v =>
      hF m _ (sub_add_cancel m e).symm _ (Submodule.mem_map_of_mem v.2)

variable {F : ∀ m, ↥(LinearMap.ker d ⊓ A m) →ₗ[k] ↥(LinearMap.ker d' ⊓ A' m)}
  {hF : ∀ m m', m = m' + e → ∀ z : ↥(LinearMap.ker d ⊓ A m'), (z : V) ∈ (A m).map d →
    (F m' z : V') ∈ (A' m).map d'}

include hs' in
/-- The extension has the given values on boundaries. -/
theorem apply_extend (m : ι) (v : A m) :
    d' (extend (s' := s') hs hd F hF m v) = F (m - e) (toCycles hd m v) := by
  change d' ((F m _ : V') + s' m _) = _
  rw [map_add, LinearMap.mem_ker.1 (F m _).2.1, zero_add, hs']
  rfl

/-- The extension has the given values on cycles. -/
theorem extend_eq {m : ι} {v : A m} (hv : d v = 0) :
    (extend (s' := s') hs hd F hF m v : V') = F m ⟨v, LinearMap.mem_ker.2 hv, v.2⟩ := by
  have h : toCycles hd m v = 0 := Subtype.ext hv
  change (F m _ : V') + s' m ⟨F (m - e) (toCycles hd m v), _⟩ = _
  have h' : (⟨F (m - e) (toCycles hd m v), hF m _ (sub_add_cancel m e).symm _
      (Submodule.mem_map_of_mem v.2)⟩ : ↥((A' m).map d')) = 0 := Subtype.ext (by simp [h])
  rw [h', map_zero, Submodule.coe_zero, add_zero]
  exact congrArg _ (congrArg _ (Subtype.ext (cyclePart_eq_self hs hv)))

include hs' in
/-- The extension commutes with the differentials. -/
theorem extend_comm (m m' : ι) (hm : m = m' + e) (v : A m) (u : A m') (hu : (u : V) = d v) :
    (extend (s' := s') hs hd F hF m' u : V') = d' (extend (s' := s') hs hd F hF m v) := by
  rw [apply_extend hs hs' hd, extend_eq hs hd (hu ▸ hd.sq m v v.2)]
  exact coe_apply_congr F (by rw [hm, add_sub_cancel_right]) hu

variable {G : ∀ m, ↥(LinearMap.ker d' ⊓ A' m) →ₗ[k] ↥(LinearMap.ker d ⊓ A m)}
  {hG : ∀ m m', m = m' + e → ∀ z : ↥(LinearMap.ker d' ⊓ A' m'), (z : V') ∈ (A' m).map d' →
    (G m' z : V) ∈ (A m).map d}

/-- Going there and back with the extensions. -/
theorem extend_extend (m : ι) (v : A m) :
    (extend (s' := s) hs' hd' G hG m (extend (s' := s') hs hd F hF m v) : V) =
      G m (F m (cyclePart hs m v)) +
        s m ⟨G (m - e) (F (m - e) (toCycles hd m v)), hG m _ (sub_add_cancel m e).symm _
          (hF m _ (sub_add_cancel m e).symm _ (Submodule.mem_map_of_mem v.2))⟩ := by
  set w := extend (s' := s') hs hd F hF m v with hw
  have hdw : d' w = F (m - e) (toCycles hd m v) := apply_extend hs hs' hd m v
  have h₁ : toCycles hd' m w = F (m - e) (toCycles hd m v) := Subtype.ext hdw
  have h₂ : cyclePart hs' m w = F m (cyclePart hs m v) := Subtype.ext <| by
    have h := cyclePart_add hs' m w
    have h' : (w : V') = F m (cyclePart hs m v) + s' m (d'.submoduleMap (A' m) w) := by
      have : d'.submoduleMap (A' m) w = ⟨F (m - e) (toCycles hd m v),
          hF m _ (sub_add_cancel m e).symm _ (Submodule.mem_map_of_mem v.2)⟩ := Subtype.ext hdw
      rw [this]
      rfl
    exact add_right_cancel (h.trans h')
  change (G m (cyclePart hs' m w) : V) + s m _ = _
  rw [h₂]
  refine congrArg _ (congrArg _ (congrArg _ (Subtype.ext ?_)))
  exact congrArg (fun x => (G (m - e) x : V)) h₁

/-- The homotopy between the identity and the extensions. -/
def homotopy (hGF : ∀ m m', m = m' + e → ∀ z : ↥(LinearMap.ker d ⊓ A m'),
      (z : V) - G m' (F m' z) ∈ (A m).map d) (m : ι) : A m →ₗ[k] A (m + e) :=
  s (m + e) ∘ₗ LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ (LinearMap.id - G m ∘ₗ F m))
    (fun z => hGF (m + e) m rfl z) ∘ₗ cyclePart hs m

/-- **The extensions are inverse up to homotopy** when the maps of the cycles are inverse up to
boundaries. -/
theorem sub_extend_extend (hGF : ∀ m m', m = m' + e → ∀ z : ↥(LinearMap.ker d ⊓ A m'),
      (z : V) - G m' (F m' z) ∈ (A m).map d) (m m' : ι) (hm : m = m' + e) (v : A m) (u : A m')
    (hu : (u : V) = d v) :
    (v : V) - extend (s' := s) hs' hd' G hG m (extend (s' := s') hs hd F hF m v) =
      d (homotopy hs hGF m v) + homotopy hs hGF m' u := by
  have hdu : d u = 0 := hu ▸ hd.sq m v v.2
  have h₁ : d (homotopy hs hGF m v) = cyclePart hs m v - G m (F m (cyclePart hs m v)) := hs _ _
  have h₂ : (homotopy hs hGF m' u : V) = s m (d.submoduleMap (A m) v) -
      s m ⟨G (m - e) (F (m - e) (toCycles hd m v)), hG m _ (sub_add_cancel m e).symm _
        (hF m _ (sub_add_cancel m e).symm _ (Submodule.mem_map_of_mem v.2))⟩ := by
    rw [← Submodule.coe_sub, ← map_sub]
    refine coe_apply_congr s hm.symm ?_
    change (cyclePart hs m' u : V) - G m' (F m' (cyclePart hs m' u)) = d v - _
    rw [cyclePart_eq_self hs hdu, hu]
    refine congrArg _ (coe_apply_congr (fun m => G m ∘ₗ F m) (by rw [hm, add_sub_cancel_right]) ?_)
    exact (cyclePart_eq_self hs hdu).trans hu
  rw [extend_extend hs hs' hd hd', h₁, h₂]
  nth_rewrite 1 [← cyclePart_add hs m v]
  abel

end Split

/-- A submodule of a free submodule of finite rank is free of finite rank. -/
theorem free_and_finite_of_le [IsDomain k] [IsPrincipalIdealRing k] {B C : Submodule k V}
    (h : B ≤ C) [Module.Free k C] [Module.Finite k C] : Module.Free k B ∧ Module.Finite k B :=
  ⟨Module.Free.of_equiv (Submodule.submoduleOfEquivOfLe h),
    Module.Finite.equiv (Submodule.submoduleOfEquivOfLe h)⟩

/-- The differential on a free piece has a section. -/
theorem exists_section [IsDomain k] [IsPrincipalIdealRing k] (hd : IsComplex d A e)
    (hA : ∀ m, Module.Free k (A m) ∧ Module.Finite k (A m)) :
    ∃ s : ∀ m, ↥((A m).map d) →ₗ[k] A m, ∀ m b, d (s m b) = b := by
  have h : ∀ m, ∃ s : ↥((A m).map d) →ₗ[k] A m, ∀ b, d (s b) = b := fun m => by
    have := (hA (m - e)).1
    have := (hA (m - e)).2
    have := (free_and_finite_of_le (k := k) (B := (A m).map d) (C := A (m - e)) (by
      rintro _ ⟨v, hv, rfl⟩
      exact hd.map_mem m _ (sub_add_cancel m e).symm v hv)).1
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (d.submoduleMap (A m)) LinearMap.id
      (LinearMap.submoduleMap_surjective d (A m))
    exact ⟨s, fun b => congrArg Subtype.val (LinearMap.congr_fun hs b)⟩
  choose s hs using h
  exact ⟨s, hs⟩

/-- An isomorphism of homology lifts to the cycles. -/
theorem exists_lift [IsDomain k] [IsPrincipalIdealRing k]
    (hA : ∀ m, Module.Free k (A m) ∧ Module.Finite k (A m))
    (φ : ∀ m, cyclesModBoundaries d (A m) (A (m + e)) →ₗ[k]
      cyclesModBoundaries d' (A' m) (A' (m + e))) :
    ∃ F : ∀ m, ↥(LinearMap.ker d ⊓ A m) →ₗ[k] ↥(LinearMap.ker d' ⊓ A' m), ∀ m z,
      (Submodule.Quotient.mk (F m z) : cyclesModBoundaries d' (A' m) (A' (m + e))) =
        φ m (Submodule.Quotient.mk z) := by
  have h : ∀ m, ∃ F : ↥(LinearMap.ker d ⊓ A m) →ₗ[k] ↥(LinearMap.ker d' ⊓ A' m), ∀ z,
      (Submodule.Quotient.mk (F z) : cyclesModBoundaries d' (A' m) (A' (m + e))) =
        φ m (Submodule.Quotient.mk z) := fun m => by
    have := (hA m).1
    have := (hA m).2
    have := (free_and_finite_of_le (k := k) (B := LinearMap.ker d ⊓ A m) inf_le_right).1
    obtain ⟨F, hF⟩ := Module.projective_lifting_property (Submodule.mkQ _)
      (φ m ∘ₗ Submodule.mkQ _) (Submodule.mkQ_surjective
        (((A' (m + e)).map d').comap (LinearMap.ker d' ⊓ A' m).subtype))
    exact ⟨F, fun z => LinearMap.congr_fun hF z⟩
  choose F hF using h
  exact ⟨F, hF⟩

/-- **Isomorphic homology comes from maps that are inverse up to homotopy.**  Two complexes of
free modules of finite rank over a principal ideal domain with isomorphic homology in every degree
are homotopy equivalent. -/
theorem nonempty_equivalence [IsDomain k] [IsPrincipalIdealRing k]
    (hd : IsComplex d A e) (hd' : IsComplex d' A' e)
    (hA : ∀ m, Module.Free k (A m) ∧ Module.Finite k (A m))
    (hA' : ∀ m, Module.Free k (A' m) ∧ Module.Finite k (A' m))
    (h : ∀ m, Nonempty (cyclesModBoundaries d (A m) (A (m + e)) ≃ₗ[k]
      cyclesModBoundaries d' (A' m) (A' (m + e)))) :
    Nonempty (Equivalence d A d' A' e) := by
  have φ := fun m => (h m).some
  obtain ⟨s, hs⟩ := exists_section hd hA
  obtain ⟨s', hs'⟩ := exists_section hd' hA'
  obtain ⟨F, hF⟩ := exists_lift hA fun m => (φ m).toLinearMap
  obtain ⟨G, hG⟩ := exists_lift hA' fun m => (φ m).symm.toLinearMap
  have hF₁ : ∀ m m', m = m' + e → ∀ z : ↥(LinearMap.ker d ⊓ A m'), (z : V) ∈ (A m).map d →
      (F m' z : V') ∈ (A' m).map d' := by
    rintro _ m rfl z ⟨w, hw, hwz⟩
    obtain ⟨w', hw', h'⟩ := (mk_eq_zero_iff (F m z)).1 (by
      rw [hF, (mk_eq_zero_iff z).2 ⟨w, hw, hwz⟩, map_zero])
    exact ⟨w', hw', h'⟩
  have hG₁ : ∀ m m', m = m' + e → ∀ z : ↥(LinearMap.ker d' ⊓ A' m'), (z : V') ∈ (A' m).map d' →
      (G m' z : V) ∈ (A m).map d := by
    rintro _ m rfl z ⟨w, hw, hwz⟩
    obtain ⟨w', hw', h'⟩ := (mk_eq_zero_iff (G m z)).1 (by
      rw [hG, (mk_eq_zero_iff z).2 ⟨w, hw, hwz⟩, map_zero])
    exact ⟨w', hw', h'⟩
  have hGF : ∀ m m', m = m' + e → ∀ z : ↥(LinearMap.ker d ⊓ A m'),
      (z : V) - G m' (F m' z) ∈ (A m).map d := by
    rintro _ m rfl z
    obtain ⟨w', hw', h'⟩ := (mk_eq_zero_iff (z - G m (F m z))).1 (by
      rw [Submodule.Quotient.mk_sub, hG, hF]
      simp)
    exact ⟨w', hw', h'⟩
  have hFG : ∀ m m', m = m' + e → ∀ z : ↥(LinearMap.ker d' ⊓ A' m'),
      (z : V') - F m' (G m' z) ∈ (A' m).map d' := by
    rintro _ m rfl z
    obtain ⟨w', hw', h'⟩ := (mk_eq_zero_iff (z - F m (G m z))).1 (by
      rw [Submodule.Quotient.mk_sub, hF, hG]
      simp)
    exact ⟨w', hw', h'⟩
  exact ⟨{
    toMap := extend (s' := s') hs hd F hF₁
    invMap := extend (s' := s) hs' hd' G hG₁
    htpy := homotopy hs hGF
    htpy' := homotopy hs' hFG
    comm := extend_comm hs hs' hd
    comm' := extend_comm hs' hs hd'
    sub_eq := sub_extend_extend hs hs' hd hd' hGF
    sub_eq' := sub_extend_extend hs' hs hd' hd hFG }⟩

end FurtherNotions.SignedKnotFloer

end
