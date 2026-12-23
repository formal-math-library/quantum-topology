/-
The planes to which a solution of a gluing problem deforms planes of reflections.
-/
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Hyperbolic.Reflection.Determination
import Canon.Lemmas.Hyperbolic.Reflection.HalfPairs
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.Kleinian.Gluing.DomainComplement
import Canon.Lemmas.Kleinian.Gluing.HalfTurnDisc
import Canon.Lemmas.Kleinian.Gluing.ReflectionSide
import Canon.Lemmas.Kleinian.Gluing.TreeRepresentation
import Canon.Lemmas.Kleinian.Gluing.TripleSignIsotopy

/-!
# Deformed planes

A solution of a gluing problem deforms the reflection of a group in a plane to the reflection in
a plane, oriented so that the points of the limit set and the discs in the cap of the first plane
go into the cap of the second.  This plane is unique, moves with the group, keeps caps disjoint
when the two planes do not cross, and keeps clear of the image of every disc beyond the first
plane.  Along an isotopy that conjugates the orientation-preserving elements into Möbius
transformations the orientation of three orthogonal planes is kept.

## Main definitions

* `Kleinian.Gluing.GluingData.translates`: the translates of the discs of a group.
* `Kleinian.Gluing.GluingData.settled`: the part of a cap on the limit set or in discs inside it.
* `Kleinian.Gluing.GluingData.Solution.IsDeformedWall`: deformed planes.

## Main results

* `Kleinian.Gluing.GluingData.Solution.exists_isDeformedWall`
* `Kleinian.Gluing.GluingData.Solution.IsDeformedWall.eq`, `.transport`, `.disjoint_cap`,
  `.cap_subset`, `.tripleSign_eq`: the properties.
-/

open Set Function Hyperbolic
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing.GluingData

variable {I J : Type*} (𝒢 : GluingData I J)

/-- The translates of the discs of a group. -/
def translates (i : I) : Set (Set (OnePoint ℂ)) :=
  {W | ∃ j, 𝒢.piece j = i ∧ ∃ g ∈ 𝒢.G i, sphereMap g '' 𝒢.U j = W}

/-- The points of the cap of a plane on the limit set of a group, and those in a translate of a
disc inside the cap. -/
def settled (i : I) (u : Wall) : Set (OnePoint ℂ) :=
  {x | x ∈ u.cap ∧ (x ∈ 𝒢.domain i → ∃ W ∈ 𝒢.translates i, x ∈ W ∧ W ⊆ u.cap)}

/-- A smaller cap has fewer settled points. -/
theorem settled_mono {i : I} {u v : Wall} (h : u.cap ⊆ v.cap) :
    𝒢.settled i u ⊆ 𝒢.settled i v := fun _ hx =>
  ⟨h hx.1, fun hd => (hx.2 hd).imp fun _ hW => ⟨hW.1, hW.2.1, hW.2.2.trans h⟩⟩

/-- The domain is the union of the translates. -/
theorem mem_domain_iff {i : I} {x : OnePoint ℂ} :
    x ∈ 𝒢.domain i ↔ ∃ W ∈ 𝒢.translates i, x ∈ W := by
  simp only [domain, mem_iUnion, translates]
  exact ⟨fun ⟨j, hj, g, hg, hx⟩ => ⟨_, ⟨j, hj, g, hg, rfl⟩, hx⟩,
    fun ⟨_, ⟨j, hj, g, hg, e⟩, hx⟩ => ⟨j, hj, g, hg, e ▸ hx⟩⟩

/-- An element of the group moves translates to translates. -/
theorem image_mem_translates {i : I} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ 𝒢.G i)
    {W : Set (OnePoint ℂ)} (hW : W ∈ 𝒢.translates i) :
    sphereMap g '' W ∈ 𝒢.translates i := by
  obtain ⟨j, hj, h, hh, rfl⟩ := hW
  exact ⟨j, hj, g * h, mul_mem hg hh, image_sphereMap_mul g h _⟩

variable {𝒢} (hv : 𝒢.IsValid)
include hv

/-- Translates are Jordan discs with boundary on the limit set. -/
theorem IsValid.isJordanDisc_translate {i : I} {W : Set (OnePoint ℂ)}
    (hW : W ∈ 𝒢.translates i) : IsJordanDisc W ∧ frontier W ⊆ (𝒢.domain i)ᶜ := by
  obtain ⟨j, rfl, g, hg, rfl⟩ := hW
  refine ⟨(hv.isJordanDisc j).sphereMap_image g, ?_⟩
  rw [show sphereMap g '' 𝒢.U j = sphereHomeomorph g '' 𝒢.U j from rfl,
    ← (sphereHomeomorph g).image_frontier]
  rintro _ ⟨y, hy, rfl⟩ hmem
  refine hv.frontier_subset j hy ?_
  have := 𝒢.sphereMap_mem_domain (inv_mem hg) hmem
  rwa [show sphereMap g⁻¹ (sphereHomeomorph g y) = y from sphereMap_inv_apply g y] at this

/-- Translates that meet are equal. -/
theorem IsValid.translate_eq_or_disjoint {i : I} {W W' : Set (OnePoint ℂ)}
    (hW : W ∈ 𝒢.translates i) (hW' : W' ∈ 𝒢.translates i) : W = W' ∨ Disjoint W W' := by
  obtain ⟨j, hj, g, hg, rfl⟩ := hW
  obtain ⟨k, hk, h, hh, rfl⟩ := hW'
  refine or_iff_not_imp_right.2 fun hd => ?_
  obtain ⟨x, ⟨a, ha, rfl⟩, b, hb, hx⟩ := not_disjoint_iff.1 hd
  obtain ⟨rfl, hstab⟩ := hv.precise j k (hj.trans hk.symm) (h⁻¹ * g)
    (by rw [hj]; exact mul_mem (inv_mem hh) hg)
    ⟨b, ⟨a, ha, by rw [sphereMap_mul, ← hx, sphereMap_inv_apply]⟩, hb⟩
  have := congrArg (sphereMap h '' ·) (mem_setStabiliser.1 hstab.2)
  simp only [← image_sphereMap_mul, mul_inv_cancel_left] at this
  exact this

/-- Some point of a cap is settled. -/
theorem IsValid.nonempty_settled {i : I} {u : Wall} (hu : u.refl ∈ 𝒢.G i) :
    (𝒢.settled i u).Nonempty := by
  by_cases h : ∃ x ∈ u.cap, x ∉ 𝒢.domain i
  · obtain ⟨x, hx, hd⟩ := h
    exact ⟨x, hx, fun hd' => absurd hd' hd⟩
  push Not at h
  obtain ⟨x, hx⟩ := u.nonempty_cap UpperHalfSpace.basePoint
  obtain ⟨W, hW, hxW⟩ := 𝒢.mem_domain_iff.1 (h x hx)
  obtain ⟨hJ, hfr⟩ := hv.isJordanDisc_translate hW
  have hcap : u.cap ⊆ W :=
    u.isPreconnected_cap.subset_of_closure_inter_subset hJ.isOpen ⟨x, hx, hxW⟩
      fun w ⟨hw, hwu⟩ => by
        by_contra hwW
        exact hfr (by rw [hJ.isOpen.frontier_eq]; exact ⟨hw, hwW⟩) (h w hwu)
  have hneg : u.neg.cap ⊆ sphereMap u.refl '' W := fun w hw =>
    ⟨sphereMap u.refl w, hcap (u.sphereMap_refl_mem_cap.2 hw), u.sphereMap_refl_refl w⟩
  rcases hv.translate_eq_or_disjoint hW (𝒢.image_mem_translates hu hW) with e | e
  · obtain ⟨p, hp⟩ := hJ.exterior_nonempty
    refine absurd ?_ hp
    rcases u.mem_cap_or_idealValue_eq_zero p with hc | hc | hc
    · exact subset_closure (hcap hc)
    · exact subset_closure (e ▸ hneg hc)
    · exact closure_mono hcap (u.mem_closure_cap hc)
  refine ⟨x, hx, fun _ => ⟨W, hW, hxW, fun y hy => ?_⟩⟩
  rcases u.mem_cap_or_idealValue_eq_zero y with hc | hc | hc
  · exact hc
  · exact absurd (hneg hc) (Set.disjoint_left.1 e hy)
  · have hc' : u.neg.idealValue y = 0 := by rw [Wall.idealValue_neg, hc, neg_zero]
    obtain ⟨z, hzW, hz⟩ := mem_closure_iff.1 (u.neg.mem_closure_cap hc') W hJ.isOpen hy
    exact absurd (hneg hz) (Set.disjoint_left.1 e hzW)

/-- Three points of the sphere are outside the domain. -/
theorem IsValid.exists_three_notMem_domain (i : I) : ∃ a b c : OnePoint ℂ,
    a ∈ (𝒢.domain i)ᶜ ∧ b ∈ (𝒢.domain i)ᶜ ∧ c ∈ (𝒢.domain i)ᶜ ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  by_cases h : ∃ j, 𝒢.piece j = i
  · obtain ⟨j, rfl⟩ := h
    obtain ⟨a, b, c, ha, hb, hc, hne⟩ := (hv.isJordanDisc j).exists_three_mem_frontier
    exact ⟨a, b, c, hv.frontier_subset j ha, hv.frontier_subset j hb, hv.frontier_subset j hc, hne⟩
  have hd : ∀ x, x ∈ (𝒢.domain i)ᶜ := fun x => by
    simp only [mem_compl_iff, domain, mem_iUnion]
    rintro ⟨j, hj, -⟩
    exact h ⟨j, hj⟩
  exact ⟨((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty, hd _, hd _, hd _,
    by simp, OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩

omit hv

namespace Solution

variable (sol : 𝒢.Solution)

/-- A deformed element carries the image of a translate to that of the moved translate. -/
theorem image_translate {i : I} (g : 𝒢.G i) {W : Set (OnePoint ℂ)} (hW : W ∈ 𝒢.translates i) :
    sphereMap (sol.ρ i g) '' (sol.ψ i '' W) =
      sol.ψ i '' (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' W) := by
  obtain ⟨j, rfl, h, hh, rfl⟩ := hW
  have e := sol.image_conj j (g * ⟨h, hh⟩)
  rw [← sol.image_conj j ⟨h, hh⟩, ← image_sphereMap_mul, ← map_mul, e, ← image_sphereMap_mul]
  rfl

/-- The plane `w` is the deformed plane of `u`: its reflection is the deformed reflection and
the settled points of the two caps go into the matching caps. -/
structure IsDeformedWall (i : I) (u w : Wall) : Prop where
  /-- The reflection is in the group. -/
  refl_mem : u.refl ∈ 𝒢.G i
  /-- The reflection is the deformed reflection. -/
  refl_eq : w.refl = sol.ρ i ⟨u.refl, refl_mem⟩
  /-- The cap receives the settled points. -/
  mapsTo : MapsTo (sol.ψ i) (𝒢.settled i u) w.cap
  /-- So does the opposite cap. -/
  mapsTo_neg : MapsTo (sol.ψ i) (𝒢.settled i u.neg) w.neg.cap
  /-- The circle has two points of the limit set. -/
  exists_two : ∃ x ∈ (𝒢.domain i)ᶜ, ∃ y ∈ (𝒢.domain i)ᶜ,
    x ≠ y ∧ u.idealValue x = 0 ∧ u.idealValue y = 0

/-- **Deformed planes exist.** -/
theorem exists_isDeformedWall (hv : 𝒢.IsValid) {i : I} {u : Wall} (hu : u.refl ∈ 𝒢.G i) :
    ∃ w, sol.IsDeformedWall i u w := by
  set r : 𝒢.G i := ⟨u.refl, hu⟩
  have hr : r * r = 1 := Subtype.ext u.refl_mul_refl
  have hor : sol.ρ i r ∉ orientationPreserving := fun h => by
    have h' := orientationSign_eq_one_iff.2 ((sol.orientation i r).1 h)
    rw [show (r : UpperHalfSpace ≃ᵢ UpperHalfSpace) = u.refl from rfl,
      u.orientationSign_refl] at h'
    exact absurd h' (by decide)
  obtain ⟨w, hw, hpts, hdiscs, htwo⟩ := exists_refl_eq_of_conjugates_off_discs
    (u := u) (g := sol.ρ i r) (by rw [← map_mul, hr, map_one]) hor (sol.ψ i)
    (L := (𝒢.domain i)ᶜ) (DS := 𝒢.translates i)
    (fun x hx => 𝒢.mem_domain_iff.1 (not_not.1 hx))
    (fun W hW => (hv.isJordanDisc_translate hW).1)
    (fun W hW W' hW' => hv.translate_eq_or_disjoint hW hW')
    (fun W hW => Set.disjoint_left.2 fun x hx hx' => hx' (𝒢.mem_domain_iff.2 ⟨W, hW, hx⟩))
    (fun W hW => (hv.isJordanDisc_translate hW).2)
    (fun W hW => 𝒢.image_mem_translates hu hW)
    (fun x hx => sol.conj i r x hx)
    (fun W hW => sol.image_translate r hW)
  refine ⟨w, hu, hw, fun x hx => ?_, fun x hx => ?_, htwo⟩
  · by_cases hd : x ∈ 𝒢.domain i
    · obtain ⟨W, hW, hxW, hWu⟩ := hx.2 hd
      exact (hdiscs W hW).1 hWu (mem_image_of_mem _ hxW)
    · exact (hpts x hd).1 hx.1
  · by_cases hd : x ∈ 𝒢.domain i
    · obtain ⟨W, hW, hxW, hWu⟩ := hx.2 hd
      exact (hdiscs W hW).2 hWu (mem_image_of_mem _ hxW)
    · exact (hpts x hd).2 hx.1

namespace IsDeformedWall

variable {sol} {i : I} {u u' u'' w w' w'' : Wall} (hv : 𝒢.IsValid)
include hv

/-- **The deformed plane is unique.** -/
theorem eq (h : sol.IsDeformedWall i u w) (h' : sol.IsDeformedWall i u w') : w = w' := by
  rcases Wall.eq_or_eq_neg_of_refl_eq (h'.refl_eq.trans h.refl_eq.symm) with e | e
  · exact e
  obtain ⟨x, hx⟩ := hv.nonempty_settled h.refl_mem
  have h₁ := h.mapsTo hx
  rw [e] at h₁
  exact absurd h₁ (Set.disjoint_left.1 w'.disjoint_cap_neg (h'.mapsTo hx))

omit hv in
/-- **Deformed planes move with the group.** -/
theorem transport (h : sol.IsDeformedWall i u w) (g : 𝒢.G i)
    (hu : ∀ p, u'.value ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = u.value p)
    (hw : ∀ p, w'.value (sol.ρ i g p) = w.value p) : sol.IsDeformedWall i u' w' := by
  have hmem : u'.refl ∈ 𝒢.G i := by
    rw [← Wall.conj_refl hu]
    exact mul_mem (mul_mem g.2 h.refl_mem) (inv_mem g.2)
  have hback : ∀ {v v' : Wall},
      (∀ p, v'.value ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = v.value p) →
      ∀ x ∈ 𝒢.settled i v',
        sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ x ∈ 𝒢.settled i v := by
    intro v v' hvv x hx
    refine ⟨(Wall.sphereMap_mem_cap_iff hvv _).1 (by rw [sphereMap_apply_inv]; exact hx.1),
      fun hd => ?_⟩
    obtain ⟨W, hW, hxW, hWv⟩ := hx.2 (by
      simpa only [sphereMap_apply_inv] using 𝒢.sphereMap_mem_domain g.2 hd)
    refine ⟨_, 𝒢.image_mem_translates (inv_mem g.2) hW, mem_image_of_mem _ hxW, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (Wall.sphereMap_mem_cap_iff hvv _).1 (by rw [sphereMap_apply_inv]; exact hWv hy)
  have hψ : ∀ {v v' t t' : Wall},
      (∀ p, v'.value ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = v.value p) →
      (∀ p, t'.value (sol.ρ i g p) = t.value p) →
      MapsTo (sol.ψ i) (𝒢.settled i v) t.cap → MapsTo (sol.ψ i) (𝒢.settled i v') t'.cap := by
    intro v v' t t' hvv htt hmaps x hx
    have hy := hback hvv x hx
    set y := sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ x
    have hxy : sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) y = x := sphereMap_apply_inv _ _
    by_cases hd : y ∈ 𝒢.domain i
    · obtain ⟨W, hW, hyW, hWv⟩ := hy.2 hd
      have hsub : sol.ψ i '' W ⊆ t.cap := by
        rintro _ ⟨z, hz, rfl⟩
        exact hmaps ⟨hWv hz, fun _ => ⟨W, hW, hz, hWv⟩⟩
      have hxW : sol.ψ i x ∈ sphereMap (sol.ρ i g) '' (sol.ψ i '' W) := by
        rw [sol.image_translate g hW, ← hxy]
        exact mem_image_of_mem _ (mem_image_of_mem _ hyW)
      obtain ⟨z, hz, e⟩ := hxW
      rw [← e]
      exact (Wall.sphereMap_mem_cap_iff htt z).2 (hsub hz)
    · rw [← hxy, sol.conj i g y hd]
      exact (Wall.sphereMap_mem_cap_iff htt _).2 (hmaps hy)
  have hnegu : ∀ p, u'.neg.value ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = u.neg.value p :=
    fun p => by rw [Wall.value_neg, Wall.value_neg, hu]
  have hnegw : ∀ p, w'.neg.value (sol.ρ i g p) = w.neg.value p :=
    fun p => by rw [Wall.value_neg, Wall.value_neg, hw]
  refine ⟨hmem, ?_, hψ hu hw h.mapsTo, hψ hnegu hnegw h.mapsTo_neg, ?_⟩
  · rw [← Wall.conj_refl hw, h.refl_eq, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg (sol.ρ i) (Subtype.ext (Wall.conj_refl hu))
  · obtain ⟨x, hx, y, hy, hne, hux, huy⟩ := h.exists_two
    have hfix : ∀ z, u.idealValue z = 0 →
        u'.idealValue (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) z) = 0 := fun z hz => by
      rw [← Wall.sphereMap_refl_eq_self_iff, ← Wall.conj_refl hu, sphereMap_mul, sphereMap_mul,
        sphereMap_inv_apply, Wall.sphereMap_refl_eq_self hz]
    have hΛ : ∀ z ∈ (𝒢.domain i)ᶜ,
        sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) z ∈ (𝒢.domain i)ᶜ := fun z hz hd => by
      have := 𝒢.sphereMap_mem_domain (inv_mem g.2) hd
      rw [sphereMap_inv_apply] at this
      exact hz this
    exact ⟨_, hΛ x hx, _, hΛ y hy, (sphereHomeomorph _).injective.ne hne, hfix x hux,
      hfix y huy⟩

/-- **Caps stay disjoint.** -/
theorem disjoint_cap (h : sol.IsDeformedWall i u w) (h' : sol.IsDeformedWall i u' w')
    (hd : Disjoint u.cap u'.cap) (hne : 1 ≤ |w.inner w'|) : Disjoint w.cap w'.cap := by
  have hsub : ∀ {a b : Wall}, Disjoint a.cap b.cap → b.cap ⊆ a.neg.cap := fun {a b} hab z hz => by
    rcases a.mem_cap_or_idealValue_eq_zero z with hc | hc | hc
    · exact absurd hz (Set.disjoint_left.1 hab hc)
    · exact hc
    · obtain ⟨y, hyb, hya⟩ := mem_closure_iff.1 (a.mem_closure_cap hc) b.cap b.isOpen_cap hz
      exact absurd hyb (Set.disjoint_left.1 hab hya)
  obtain ⟨x, hx⟩ := hv.nonempty_settled h'.refl_mem
  obtain ⟨y, hy⟩ := hv.nonempty_settled h.refl_mem
  obtain ⟨p, hp, q, hq, hpq, hup, huq⟩ := h.exists_two
  have hzero : ∀ z ∈ (𝒢.domain i)ᶜ, u.idealValue z = 0 → w.idealValue (sol.ψ i z) = 0 :=
    fun z hz hu => by
      rw [← Wall.sphereMap_refl_eq_self_iff, h.refl_eq, ← sol.conj i _ z hz]
      exact congrArg (sol.ψ i) (Wall.sphereMap_refl_eq_self hu)
  have hout : ∀ z ∈ (𝒢.domain i)ᶜ, u.idealValue z = 0 → sol.ψ i z ∉ w'.cap := fun z hz hu => by
    rcases u'.mem_cap_or_idealValue_eq_zero z with hc | hc | hc
    · obtain ⟨t, htu', htu⟩ := mem_closure_iff.1 (u.mem_closure_cap hu) u'.cap u'.isOpen_cap hc
      exact absurd htu' (Set.disjoint_left.1 hd htu)
    · exact Set.disjoint_right.1 w'.disjoint_cap_neg
        (h'.mapsTo_neg ⟨hc, fun hd' => absurd hd' hz⟩)
    · intro hmem
      have hmem' : w'.idealValue (sol.ψ i z) < 0 := hmem
      have : w'.idealValue (sol.ψ i z) = 0 := by
        rw [← Wall.sphereMap_refl_eq_self_iff, h'.refl_eq, ← sol.conj i _ z hz]
        exact congrArg (sol.ψ i) (Wall.sphereMap_refl_eq_self hc)
      linarith
  exact Wall.disjoint_cap_of_points hne (h'.mapsTo hx)
    (h.mapsTo_neg (𝒢.settled_mono (hsub hd) hx)) (h.mapsTo hy)
    (h'.mapsTo_neg (𝒢.settled_mono (hsub hd.symm) hy)) ((sol.ψ i).injective.ne hpq)
    (hzero p hp hup) (hzero q hq huq) (hout p hp hup) (hout q hq huq)

omit hv in
/-- **The cap keeps clear of the discs beyond.** -/
theorem cap_subset (h : sol.IsDeformedWall i u w) {W : Set (OnePoint ℂ)}
    (hW : W ∈ 𝒢.translates i) (hsub : W ⊆ u.neg.cap) :
    w.cap ⊆ (closure (sol.ψ i '' W))ᶜ := by
  intro z hz hzW
  obtain ⟨t, htw, y, hy, rfl⟩ := mem_closure_iff.1 hzW w.cap w.isOpen_cap hz
  exact Set.disjoint_left.1 w.disjoint_cap_neg htw
    (h.mapsTo_neg ⟨hsub hy, fun _ => ⟨W, hW, hy, hsub⟩⟩)

/-- The deformed planes of orthogonal planes are orthogonal. -/
theorem inner_eq_zero (h : sol.IsDeformedWall i u w) (h' : sol.IsDeformedWall i u' w')
    (ho : u.inner u' = 0) : w.inner w' = 0 := by
  refine Wall.inner_eq_zero_of_commute ?_ fun e => ?_
  · rw [h.refl_eq, h'.refl_eq]
    exact (show Commute (⟨u.refl, h.refl_mem⟩ : 𝒢.G i) ⟨u'.refl, h'.refl_mem⟩ from
      Subtype.ext (Wall.refl_comm ho)).map _
  · rw [h.refl_eq, h'.refl_eq] at e
    have he : u.refl = u'.refl := congrArg Subtype.val (sol.ρ_injective hv i e)
    rcases Wall.eq_or_eq_neg_of_refl_eq he with rfl | rfl
    · simp [Wall.inner_self] at ho
    · have : u.inner u.neg = -u.inner u := by
        simp only [Wall.inner, Wall.neg, mul_neg, Complex.neg_re]
        ring
      rw [this, Wall.inner_self] at ho
      norm_num at ho

/-- An orientation-preserving element conjugated by the homeomorphism into a Möbius
transformation is conjugated into its deformation. -/
theorem _root_.Kleinian.Gluing.GluingData.Solution.apply_eq_of_moebius (g : 𝒢.G i)
    (hg : (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving) {A : SL(2, ℂ)}
    (hA : ∀ x, sol.ψ i (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
      moebiusAtInfinity A (sol.ψ i x)) (x : OnePoint ℂ) :
    sol.ψ i (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
      sphereMap (sol.ρ i g) (sol.ψ i x) := by
  obtain ⟨B, hB⟩ := (sol.orientation i g).2 hg
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hv.exists_three_notMem_domain i
  have hfix : ∀ z ∈ (𝒢.domain i)ᶜ, moebiusAtInfinity (B⁻¹ * A) (sol.ψ i z) = sol.ψ i z :=
    fun z hz => by
      have h₁ : moebiusAtInfinity A (sol.ψ i z) = moebiusAtInfinity B (sol.ψ i z) := by
        rw [← hA, sol.conj i g z hz, ← hB, sphereMap_moebius]
      rw [← sphereMap_moebius, map_mul, map_inv, sphereMap_mul, sphereMap_moebius A, h₁,
        ← sphereMap_moebius B, sphereMap_inv_apply]
  have h1 := moebius_eq_one_of_fixes_three ((sol.ψ i).injective.ne hab)
    ((sol.ψ i).injective.ne hac) ((sol.ψ i).injective.ne hbc) (hfix a ha) (hfix b hb) (hfix c hc)
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  rw [hA, ← sphereMap_moebius, ← h1, hB]

/-- **The orientation of three orthogonal planes is kept** along an isotopy to the homeomorphism
of the solution which conjugates the orientation-preserving elements into Möbius
transformations. -/
theorem tripleSign_eq (h : sol.IsDeformedWall i u w) (h' : sol.IsDeformedWall i u' w')
    (h'' : sol.IsDeformedWall i u'' w'') (ho : u.inner u' = 0) (ho' : u'.inner u'' = 0)
    (ho'' : u''.inner u = 0) (Ψ : ℝ → (OnePoint ℂ ≃ₜ OnePoint ℂ))
    (hΨ : ∀ x, Continuous fun t => Ψ t x) (hΨ0 : ∀ x, Ψ 0 x = x)
    (hΨ1 : ∀ x, Ψ 1 x = sol.ψ i x)
    (hconj : ∀ t (g : 𝒢.G i), (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving →
      ∃ A : SL(2, ℂ), ∀ x, Ψ t (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
        moebiusAtInfinity A (Ψ t x)) :
    Manifold3.Pattern.tripleSign w w' w'' = Manifold3.Pattern.tripleSign u u' u'' := by
  have hop : ∀ a b : Wall, a.refl * b.refl ∈ orientationPreserving := fun a b => by
    rw [← orientationSign_eq_one_iff, map_mul, Wall.orientationSign_refl,
      Wall.orientationSign_refl]
    decide
  have hprod : ∀ {a b a' b' : Wall} (ha : sol.IsDeformedWall i a a')
      (hb : sol.IsDeformedWall i b b'),
      ∀ x, Ψ 1 (sphereMap (a.refl * b.refl) x) = sphereMap (a'.refl * b'.refl) (Ψ 1 x) := by
    intro a b a' b' ha hb x
    obtain ⟨A, hA⟩ := hconj 1 ⟨_, mul_mem ha.refl_mem hb.refl_mem⟩ (hop a b)
    rw [hΨ1, hΨ1, ha.refl_eq, hb.refl_eq, ← map_mul]
    exact sol.apply_eq_of_moebius hv (⟨_, mul_mem ha.refl_mem hb.refl_mem⟩ : 𝒢.G i) (hop a b)
      (A := A) (fun y => by simpa only [hΨ1] using hA y) x
  have hfix : ∀ {a b c c' : Wall}, sol.IsDeformedWall i c c' → a.refl ∈ 𝒢.G i →
      b.refl ∈ 𝒢.G i → a.inner b = 0 → b.inner c = 0 → c.inner a = 0 →
      ∀ p, sphereMap (a.refl * b.refl) p = p → p ∈ c.cap → Ψ 1 p ∈ c'.cap := by
    intro a b c c' hc ha hb hab hbc hca p hp hpc
    rw [hΨ1]
    refine hc.mapsTo ⟨hpc, fun hd => ?_⟩
    obtain ⟨W, hW, hpW⟩ := 𝒢.mem_domain_iff.1 hd
    refine ⟨W, hW, hpW, ?_⟩
    set k := a.refl * b.refl with hk
    obtain ⟨A, hA⟩ := hop a b
    have hkW : sphereMap k '' W = W :=
      ((hv.translate_eq_or_disjoint (𝒢.image_mem_translates (mul_mem ha hb) hW) hW).resolve_right
        fun hdis => Set.disjoint_left.1 hdis (hp ▸ mem_image_of_mem _ hpW) hpW)
    have hcommk : Commute c.refl k :=
      (show Commute c.refl a.refl from Wall.refl_comm hca).mul_right
        (show Commute c.refl b.refl from (Wall.refl_comm hbc).symm)
    have hJ := (hv.isJordanDisc_translate hW).1
    have havoid : ∀ z ∈ W, c.idealValue z ≠ 0 := by
      intro z hz hz0
      have hcW : sphereMap c.refl '' W = W :=
        ((hv.translate_eq_or_disjoint (𝒢.image_mem_translates hc.refl_mem hW) hW).resolve_right
          fun hdis => Set.disjoint_left.1 hdis
            ((Wall.sphereMap_refl_eq_self hz0) ▸ mem_image_of_mem _ hz) hz)
      have hinv : ∀ x, moebiusAtInfinity A (moebiusAtInfinity A x) = x := fun x => by
        rw [← sphereMap_moebius, ← sphereMap_moebius, ← sphereMap_mul, hA,
          show a.refl * b.refl * (a.refl * b.refl) = 1 by
            rw [mul_assoc, ← mul_assoc b.refl, ← Wall.refl_comm hab, mul_assoc,
              Wall.refl_mul_refl, mul_one, Wall.refl_mul_refl], sphereMap_one]
      have hne : ∃ x, moebiusAtInfinity A x ≠ x := by
        by_contra! h1
        have : k = 1 := eq_one_of_sphereMap_eq_self fun x => by
          rw [hk, ← hA, sphereMap_moebius]
          exact h1 x
        have e : a.refl = b.refl := by
          rw [mul_eq_one_iff_eq_inv, inv_eq_of_mul_eq_one_right b.refl_mul_refl] at this
          exact this
        rcases Wall.eq_or_eq_neg_of_refl_eq e with rfl | rfl
        · simp [Wall.inner_self] at hab
        · have : a.inner a.neg = -a.inner a := by
            simp only [Wall.inner, Wall.neg, mul_neg, Complex.neg_re]
            ring
          rw [this, Wall.inner_self] at hab
          norm_num at hab
      have hp' : sphereMap k (sphereMap c.refl p) = sphereMap c.refl p := by
        rw [← sphereMap_mul, ← hcommk.eq, sphereMap_mul, hp]
      have := hJ.eq_of_isFixedPt hinv hne
        (fun x hx => by
          rw [← sphereMap_moebius, hA]
          exact hkW.subset (mem_image_of_mem _ hx))
        hpW (hcW.subset (mem_image_of_mem _ hpW))
        (by rw [← sphereMap_moebius, hA]; exact hp)
        (by rw [← sphereMap_moebius, hA]; exact hp')
      have h0 : c.idealValue p < 0 := hpc
      exact h0.ne (c.sphereMap_refl_eq_self_iff.1 this.symm)
    refine hJ.isConnected.isPreconnected.subset_left_of_subset_union c.isOpen_cap
      c.neg.isOpen_cap c.disjoint_cap_neg (fun z hz => ?_) ⟨p, hpW, hpc⟩
    rcases c.mem_cap_or_idealValue_eq_zero z with hz' | hz' | hz'
    · exact Or.inl hz'
    · exact Or.inr hz'
    · exact absurd hz' (havoid z hz)
  exact tripleSign_eq_of_isotopy ho ho' ho'' (h.inner_eq_zero hv h' ho)
    (h'.inner_eq_zero hv h'' ho') (h''.inner_eq_zero hv h ho'') Ψ hΨ hΨ0
    (fun t _ => hconj t ⟨_, mul_mem h.refl_mem h'.refl_mem⟩ (hop u u'))
    (fun t _ => hconj t ⟨_, mul_mem h'.refl_mem h''.refl_mem⟩ (hop u' u''))
    (hprod h h') (hprod h' h'')
    (hfix h'' h.refl_mem h'.refl_mem ho ho' ho'')
    (hfix h h'.refl_mem h''.refl_mem ho' ho'' ho)
    (hfix h' h''.refl_mem h.refl_mem ho'' ho ho')

end IsDeformedWall

end Solution

end Kleinian.Gluing.GluingData

end
