import Canon.Lemmas.FurtherNotions.SingularManifold.Basic
import Canon.Lemmas.FurtherNotions.SingularManifold.Cones

/-!
# The cones of a glued space as those of a manifold with singularities

The maps from the cones on the walls of a space glued from cut-open strata have the topological
properties of the maps `f` in the definition of a manifold with singularities.

## Main definitions

* `CobordismSingularities.ConeMaps.IsGlued S hw φ e`: the homeomorphisms `φ` and `e` take a space
  with strata and maps `f` to a glued space with its cones.

## Main results

* `CobordismSingularities.ConeMaps.IsGlued.isConical`: such a space is conical.
* `CobordismSingularities.ConeMaps.IsGlued.isNestedNear`: the neighbourhoods of its strata are
  compatible.
-/

open Bundle HigherBord Set Topology

open scoped ContDiff Manifold

namespace CobordismSingularities

namespace ConeSpace

variable {n k l : ℕ} {P : Fin (k + 1) → Set (TotalInf n l)}
  {B : Set ((Fin n → ℝ) × ExtSimplex l)} {h : IsConfiguration P B} {i : Fin k}
  {w : (Fin n → ℝ) × ExtSimplex l → ℝ} (hw : IsCollarHeight (P := P) (B := B) i w)
include hw

/-- The neighbourhood of the stratum of codimension `i + 1` consists of its points and those of the
lower strata whose radial coordinate is below the width. -/
theorem mem_range_cone_iff (b : Space h k) :
    b ∈ range (Sum.elim (fun q : coneSet h i w => cone hw q) (openStratum h i.succ)) ↔
      b.idx = i.succ ∨ (b.idx : ℕ) ≤ i ∧ radial i b.point < w (time h b) := by
  constructor
  · rintro ⟨⟨⟨r, z⟩, hq⟩ | y, rfl⟩
    · rcases hq.1.eq_or_lt with h0 | h0
      · obtain rfl : 0 = r := h0
        exact Or.inl (congrArg Space.idx (cone_zero hw z))
      · refine Or.inr ⟨?_, ?_⟩
        · exact (congrArg Fin.val (cone_of_pos hw (q := ⟨(r, z), hq⟩) h0).1).trans_le z.1.1.idx_le
        · change radial i (cone hw (r, z)).point < w (time h (cone hw (r, z)))
          rw [time_cone hw ⟨(r, z), hq⟩, (cone_of_pos hw (q := ⟨(r, z), hq⟩) h0).2,
            radial_setRadial_self]
          exact hq.2
    · exact Or.inl rfl
  · rintro (hb | ⟨hb, hr⟩)
    · obtain ⟨j, hj, x, hx, hoff⟩ := b
      obtain rfl : j = i.succ := hb
      exact ⟨Sum.inr ⟨⟨x, hx⟩, hoff⟩, rfl⟩
    · let a : Space h (i : ℕ) :=
        ⟨b.idx, hb, b.point, b.mem, fun i' h1 h2 => b.offWalls i' h1 (h2.trans i.is_lt)⟩
      let q := (nearHomeo hw).symm ⟨a, hr⟩
      have hq : nearHomeo hw q = ⟨a, hr⟩ := (nearHomeo hw).apply_symm_apply _
      have hoff : ∀ i' > i, radialOn h i' q.1.2.1 ≠ 0 := fun i' hi => by
        rw [← radialOn_nearHomeo_of_ne hw hi.ne', hq]
        exact b.offWalls i' (hb.trans (le_of_lt hi)) i'.is_lt
      refine ⟨Sum.inl (coneHomeo.symm ⟨q, hoff⟩), (cone_of_mem hw _).trans ?_⟩
      rw [Homeomorph.apply_symm_apply, hq]
      exact glue_repr h b

/-- Where the neighbourhood of a stratum meets that of a deeper one it lies over points of the
latter. -/
theorem openWallPoint_mem_range_cone {i' : Fin k} (hi : i' < i)
    (hw' : IsCollarHeight (P := P) (B := B) i' w) (q : coneSet h i' w)
    (hq : cone hw' q ∈
      range (Sum.elim (fun q : coneSet h i w => cone hw q) (openStratum h i.succ))) :
    openStratum h i'.succ (openWallPoint q.1.2) ∈
      range (Sum.elim (fun q : coneSet h i w => cone hw q) (openStratum h i.succ)) := by
  obtain ⟨⟨r, z⟩, hz⟩ := q
  rcases hz.1.eq_or_lt with h0 | h0
  · obtain rfl : 0 = r := h0
    exact cone_zero hw' z ▸ hq
  · have hc := cone_of_pos hw' (q := ⟨(r, z), hz⟩) h0
    rw [mem_range_cone_iff, time_cone, hc.1, hc.2, radial_setRadial hi.ne'] at hq
    rw [mem_range_cone_iff]
    refine Or.inr ⟨Nat.succ_le_of_lt hi, ?_⟩
    rcases hq with hq | hq
    · have := congrArg Fin.val hq
      have := z.1.1.idx_le
      simp only [Fin.val_succ] at *
      omega
    · exact (radial_stratumPoint hi z.1.1.point).trans_lt hq.2

end ConeSpace

namespace ConeMaps

variable {n k l : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M} {P : Fin (k + 1) → Set (TotalInf n l)}
  {B : Set ((Fin n → ℝ) × ExtSimplex l)} {h : ConeSpace.IsConfiguration P B}
  {w : (Fin n → ℝ) × ExtSimplex l → ℝ}

/-- The homeomorphism `φ` takes the space with its strata to a glued space and its strata, and with
the homeomorphisms `e` of the pulled back links with the walls it takes the maps `f` to the cones
of width `w`. -/
structure IsGlued (S : ConeMaps X M)
    (hw : ∀ i, ConeSpace.IsCollarHeight (P := P) (B := B) i w) (φ : M ≃ₜ ConeSpace.Space h k)
    (e : ∀ i, S.Links i ≃ₜ ConeSpace.OpenWall h i) : Prop where
  /-- The strata are those of the glued space. -/
  codim_eq : ∀ x, S.codim x = (φ x).idx
  /-- The width is that of the time. -/
  width_eq : ∀ x, S.width x = w (ConeSpace.time h (φ x))
  /-- The pulled back links are the walls over the strata. -/
  param_eq : ∀ i z,
    φ z.param = ConeSpace.openStratum h i.succ (ConeSpace.openWallPoint (e i z))
  /-- The open strata of the links lie in those of the walls. -/
  idx_eq : ∀ i j, ∀ x ∈ S.openLinkPoints i j, (e i (.mk j x)).1.1.idx = linkCodim j
  /-- The maps `f` are the cones. -/
  cone_eq : ∀ i q, φ (S.cone i q) = ConeSpace.cone (hw i) (q.1, e i q.2)

namespace IsGlued

variable {hw : ∀ i, ConeSpace.IsCollarHeight (P := P) (B := B) i w} {φ : M ≃ₜ ConeSpace.Space h k}
  {e : ∀ i, S.Links i ≃ₜ ConeSpace.OpenWall h i} (hS : S.IsGlued hw φ e)
include hS

/-- The width at a point of a stratum is that of the points of the wall over it. -/
theorem width_param (i : Fin k) (z : S.Links i) :
    S.width z.param = w (ConeSpace.time h (e i z).1.1) := by
  rw [hS.width_eq, hS.param_eq]
  rfl

/-- The cones correspond. -/
theorem mem_coneSet_iff (i : Fin k) (q : ℝ × S.Links i) :
    q ∈ S.coneSet i ↔ (q.1, e i q.2) ∈ ConeSpace.coneSet h i w := by
  simp only [coneSet, ConeSpace.coneSet, mem_ofPred_eq, hS.width_param]

/-- The open strata correspond. -/
theorem codim_eq_iff (j : Fin (k + 1)) (x : M) :
    S.codim x = j ↔ φ x ∈ range (ConeSpace.openStratum h j) := by
  rw [hS.codim_eq]
  constructor
  · rintro rfl
    exact ⟨⟨⟨_, (φ x).mem⟩, (φ x).offWalls⟩, rfl⟩
  · rintro ⟨y, hy⟩
    exact congrArg ConeSpace.Space.idx hy.symm

/-- The neighbourhoods of the strata correspond. -/
theorem mem_near_iff (i : Fin k) (x : M) :
    x ∈ S.near i ↔ φ x ∈ range (Sum.elim
      (fun q : ConeSpace.coneSet h i w => ConeSpace.cone (hw i) q)
      (ConeSpace.openStratum h i.succ)) := by
  constructor
  · rintro (hx | ⟨q, hq, rfl⟩)
    · obtain ⟨y, hy⟩ := (hS.codim_eq_iff _ x).1 hx
      exact ⟨Sum.inr y, hy⟩
    · exact ⟨Sum.inl ⟨_, (hS.mem_coneSet_iff i q).1 hq⟩, (hS.cone_eq i q).symm⟩
  · rintro ⟨⟨⟨r, z⟩, hq⟩ | y, hx⟩
    · obtain ⟨z, rfl⟩ := (e i).surjective z
      exact Or.inr ⟨(r, z), (hS.mem_coneSet_iff i (r, z)).2 hq,
        φ.injective ((hS.cone_eq i (r, z)).trans hx)⟩
    · exact Or.inl ((hS.codim_eq_iff _ x).2 ⟨y, hx⟩)

/-- A glued space with its cones is conical. -/
theorem isConical : S.IsConical := by
  let η : ∀ i, S.coneSet i ≃ₜ ConeSpace.coneSet h i w := fun i =>
    ((Homeomorph.refl ℝ).prodCongr (e i)).subtype (hS.mem_coneSet_iff i)
  let σ : ∀ j : Fin (k + 1), S.Stratum j ≃ₜ ConeSpace.OpenPoints P j := fun j =>
    (φ.subtype (hS.codim_eq_iff j)).trans (ConeSpace.isEmbedding_openStratum h j).toHomeomorph.symm
  have hσ : ∀ j (x : S.Stratum j), ConeSpace.openStratum h j (σ j x) = φ x := fun j x =>
    congrArg Subtype.val ((ConeSpace.isEmbedding_openStratum h j).toHomeomorph.apply_symm_apply
      (φ.subtype (hS.codim_eq_iff j) x))
  refine ⟨fun i z => ?_, fun i q hq => ?_, fun i j x r hx h0 hr => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · exact φ.injective ((hS.cone_eq i _).trans
      ((ConeSpace.cone_zero (hw i) _).trans (hS.param_eq i z).symm))
  · rw [hS.width_eq, hS.cone_eq, hS.width_param]
    exact congrArg w (ConeSpace.time_cone (hw i) ⟨_, (hS.mem_coneSet_iff i q).1 hq⟩)
  · rw [hS.codim_eq, hS.cone_eq, ← hS.idx_eq i j x hx]
    exact (ConeSpace.cone_of_pos (hw i)
      (q := ⟨_, (hS.mem_coneSet_iff i (r, .mk j x)).1 ⟨h0.le, hr⟩⟩) h0).1
  · convert (ConeSpace.isQuotientMap_cone (hw i)).1.preimage φ.continuous using 1
    exact Set.ext (hS.mem_near_iff i)
  · convert (φ.subtype (hS.mem_near_iff i)).symm.isQuotientMap.comp
      ((ConeSpace.isQuotientMap_cone (hw i)).2.comp ((η i).sumCongr (σ i.succ)).isQuotientMap)
      using 1
    refine funext fun q => (φ.subtype (hS.mem_near_iff i)).injective ?_
    rw [Function.comp_apply, Homeomorph.apply_symm_apply]
    refine Subtype.ext ?_
    rcases q with q | x
    · exact hS.cone_eq i q
    · exact (hσ _ x).symm
  · let ν : ↥(S.coneSet i ∩ {q | 0 < q.1}) ≃ₜ ↥(ConeSpace.coneSet h i w ∩ {q | 0 < q.1}) :=
      ((Homeomorph.refl ℝ).prodCongr (e i)).subtype fun q =>
        and_congr_left fun _ => hS.mem_coneSet_iff i q
    convert φ.symm.isOpenEmbedding.comp
      ((ConeSpace.isOpenEmbedding_cone (hw i)).comp ν.isOpenEmbedding) using 1
    exact funext fun q => φ.eq_symm_apply.2 (hS.cone_eq i q)

/-- The neighbourhoods of the strata of a glued space are compatible. -/
theorem isNestedNear (i : Fin k) (i' : Fin (i : ℕ)) : S.IsNestedNear i i' := by
  intro q hq hn
  rw [hS.mem_near_iff, hS.cone_eq] at hn
  rw [hS.mem_near_iff, hS.param_eq]
  exact ConeSpace.openWallPoint_mem_range_cone (hw i) (Fin.lt_def.2 i'.is_lt) (hw _)
    ⟨_, (hS.mem_coneSet_iff _ q).1 hq⟩ hn

end IsGlued

end ConeMaps

end CobordismSingularities
