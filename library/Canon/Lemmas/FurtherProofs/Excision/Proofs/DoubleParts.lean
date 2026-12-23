/-
The surfaces in the composite of two excision cobordisms.
-/
import Canon.Lemmas.FurtherProofs.Excision.Proofs.Double

/-!
# The surfaces in the composite of two excision cobordisms

The surface of the composite and the surface dual to `w₂` are made of those of the two cobordisms.

## Main results

* `FarTopology.Excision.TorusExcision.Double.preimage_early_surface`,
  `FarTopology.Excision.TorusExcision.Double.preimage_early_curve`: the first cobordism.
* `FarTopology.Excision.TorusExcision.Double.preimage_late_surface`,
  `FarTopology.Excision.TorusExcision.Double.preimage_late_curve`: the second one.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FarTopology.Excision.TorusExcision

variable {X X' : TwistedLink} {D : TorusExcision X X'}

/-- The link misses the collars. -/
theorem collar_notMem_link (D : TorusExcision X X') (k : Fin 2) (p : TorusLine) :
    D.collar k p ∉ X.link :=
  disjoint_left.1 (D.isCollarPair.1 k).2.2.2.1 ⟨p, rfl⟩

/-- The 1-manifold `ω` in the collars. -/
theorem collar_mem_curve_iff (D : TorusExcision X X') (k : Fin 2) (p : TorusLine) :
    D.collar k p ∈ X.curve ↔ p.1 ∈ D.feet := by
  have h : p ∈ D.collar k ⁻¹' X.curve ↔ p ∈ (D.feet : Set (Circle × Circle)) ×ˢ univ := by
    rw [(D.isCollarPair.1 k).2.2.2.2]
  simpa using h

/-- Points off the tori are off the slits. -/
theorem mem_unslit_of_notMem {s : ℝ} {y : X.Y} (hy : y ∉ D.tori) : (s, y) ∈ D.unslit :=
  fun h => absurd h hy

namespace StandardCobordism

variable (S : D.StandardCobordism)

/-- The first piece is embedded. -/
theorem eq_of_body_eq_body {p q : ℝ × X.Y} (hp : p.2 ∉ D.tori) (hq : q.2 ∉ D.tori)
    (h : S.body p = S.body q) : p = q :=
  S.injOn_body ⟨trivial, hp⟩ ⟨trivial, hq⟩ h

/-- The surface in the first piece. -/
theorem body_mem_surface_iff (s : ℝ) {y : X.Y} (hy : y ∉ D.tori) :
    S.body (s, y) ∈ S.surface ↔ y ∈ X.link := by
  refine ⟨fun ⟨p, hp, h⟩ => ?_, fun h => ⟨(s, y), ⟨trivial, h⟩, rfl⟩⟩
  obtain rfl := S.eq_of_body_eq_body (q := (s, y))
    (D.isCollarPair.notMem_coreTori_of_mem_link hp.2) hy h
  exact hp.2

/-- The surface misses the neck. -/
theorem neck_notMem_surface (q : (Circle × Circle) × ℂ) : S.neck q ∉ S.surface := by
  rintro ⟨p, hp, h⟩
  obtain ⟨-, h2⟩ := S.eq_of_body_eq_neck (D.isCollarPair.notMem_coreTori_of_mem_link hp.2) h
  exact D.collar_notMem_link _ _ (show D.collar _ _ ∈ X.link from congrArg Prod.snd h2 ▸ hp.2)

/-- The dual surface in the first piece. -/
private theorem body_mem_curve_iff (s : ℝ) {y : X.Y} (hy : y ∉ D.tori) :
    S.body (s, y) ∈ S.curve ↔ y ∈ X.curve := by
  refine ⟨?_, fun h => .inl ⟨(s, y), ⟨trivial, h, hy⟩, rfl⟩⟩
  rintro (⟨p, hp, h⟩ | ⟨⟨θ, z⟩, hq, h⟩)
  · obtain rfl := S.eq_of_body_eq_body (q := (s, y)) hp.2.2 hy h
    exact hp.2.1
  · have h2 := congrArg Prod.snd (S.eq_of_body_eq_neck hy h.symm).2
    rw [show y = _ from h2, D.collar_mem_curve_iff]
    exact hq.1

/-- The dual surface in the neck. -/
private theorem neck_mem_curve_iff (θ : Circle × Circle) (z : ℂ) :
    S.neck (θ, z) ∈ S.curve ↔ θ ∈ D.feet := by
  refine ⟨?_, fun h => .inr ⟨(θ, z), ⟨h, trivial⟩, rfl⟩⟩
  rintro (⟨p, hp, h⟩ | ⟨q, hq, h⟩)
  · have h2 := congrArg Prod.snd (S.eq_of_body_eq_neck hp.2.2 h).2
    have h3 := hp.2.1
    rwa [show p.2 = _ from h2, D.collar_mem_curve_iff] at h3
  · obtain rfl := S.injective_neck h
    exact hq.1

end StandardCobordism

namespace DoubleSpace

variable (P : D.DoubleSpace)

/-- The surface off the slits. -/
theorem body_mem_surface_iff {p : ℝ × X.Y} (hp : p ∈ D.unslit) :
    P.body p ∈ P.surface ↔ p.2 ∈ X.link := by
  refine ⟨fun ⟨q, hq, h⟩ => ?_, fun h => ⟨p, ⟨trivial, h⟩, rfl⟩⟩
  have h1 : q ∈ D.unslit := fun h1 =>
    absurd h1 (D.isCollarPair.notMem_coreTori_of_mem_link hq.2)
  exact P.injOn_body h1 hp h ▸ hq.2

/-- The surface misses the ring. -/
theorem ring_notMem_surface (θ : Circle × Circle) {u : ℂ} (hu : u ≠ 0) :
    P.ring (θ, u) ∉ P.surface := by
  rintro ⟨p, hp, h⟩
  have h1 : p ∈ D.unslit := fun h1 =>
    absurd h1 (D.isCollarPair.notMem_coreTori_of_mem_link hp.2)
  have h2 := congrArg Prod.snd (P.eq_of_body_eq_ring h1 hu h)
  exact D.collar_notMem_link _ _ (show D.collar _ _ ∈ X.link from h2 ▸ hp.2)

/-- The dual surface off the slits. -/
theorem body_mem_curve_iff {p : ℝ × X.Y} (hp : p ∈ D.unslit) :
    P.body p ∈ P.curve ↔ p.2 ∈ X.curve := by
  refine ⟨?_, fun h => .inl ⟨p, ⟨hp, trivial, h⟩, rfl⟩⟩
  rintro (⟨q, hq, h⟩ | ⟨⟨θ, u⟩, hq, h⟩)
  · exact P.injOn_body hq.1 hp h ▸ hq.2.2
  · have h2 := congrArg Prod.snd (P.eq_of_body_eq_ring hp hq.2 h.symm)
    rw [show p.2 = _ from h2, D.collar_mem_curve_iff]
    exact hq.1

/-- The dual surface in the ring. -/
theorem ring_mem_curve_iff (θ : Circle × Circle) {u : ℂ} (hu : u ≠ 0) :
    P.ring (θ, u) ∈ P.curve ↔ θ ∈ D.feet := by
  refine ⟨?_, fun h => .inr ⟨(θ, u), ⟨h, hu⟩, rfl⟩⟩
  rintro (⟨p, hp, h⟩ | ⟨q, hq, h⟩)
  · have h2 := congrArg Prod.snd (P.eq_of_body_eq_ring hp.1 hu h)
    have h3 := hp.2.2
    rwa [show p.2 = _ from h2, D.collar_mem_curve_iff] at h3
  · obtain rfl := P.injOn_ring (x₂ := (θ, u)) hq.2 hu h
    exact hq.1

end DoubleSpace

namespace Double

variable {S : D.StandardCobordism} {S' : D.symm.StandardCobordism} (P : Double S S')

/-- A property of the points of a standard cobordism. -/
theorem forall_of_pieces (S : D.StandardCobordism) {p : S.W → Prop}
    (hb : ∀ s, ∀ y ∉ D.tori, p (S.body (s, y))) (hn : ∀ θ z, p (S.neck (θ, z))) (x : S.W) :
    p x := by
  rcases S.cover.superset (mem_univ x) with ⟨q, hq, rfl⟩ | ⟨q, rfl⟩
  · exact hb q.1 q.2 hq.2
  · exact hn q.1 q.2

/-- The surface of the first cobordism. -/
theorem preimage_early_surface : P.early ⁻¹' P.surface = S.surface := by
  refine ext (forall_of_pieces S (fun s y hy => ?_) fun θ z => ?_)
  · rw [mem_preimage, P.early_body s y hy, P.body_mem_surface_iff (mem_unslit_of_notMem hy),
      S.body_mem_surface_iff s hy]
  · obtain ⟨u, hu, h⟩ := P.early_neck θ z
    rw [mem_preimage, h]
    exact iff_of_false (P.ring_notMem_surface θ hu) (S.neck_notMem_surface _)

/-- The dual surface of the first cobordism. -/
theorem preimage_early_curve : P.early ⁻¹' P.curve = S.curve := by
  refine ext (forall_of_pieces S (fun s y hy => ?_) fun θ z => ?_)
  · rw [mem_preimage, P.early_body s y hy, P.body_mem_curve_iff (mem_unslit_of_notMem hy),
      S.body_mem_curve_iff s hy]
  · obtain ⟨u, hu, h⟩ := P.early_neck θ z
    rw [mem_preimage, h, P.ring_mem_curve_iff θ hu, S.neck_mem_curve_iff]

/-- The surface of the second cobordism. -/
theorem preimage_late_surface : P.late ⁻¹' P.surface = S'.surface := by
  refine ext (forall_of_pieces S' (fun s y hy => ?_) fun θ z => ?_)
  · rw [mem_preimage, P.late_body s y hy,
      P.body_mem_surface_iff (mem_unslit_of_notMem (D.mapsTo_uncut hy)),
      S'.body_mem_surface_iff s hy]
    show D.uncut y ∈ X.link ↔ y ∈ X'.link
    rw [← D.image_link]
    refine ⟨fun h => ⟨_, h, D.cut_uncut y hy⟩, ?_⟩
    rintro ⟨y, h, rfl⟩
    rwa [D.uncut_cut y (D.isCollarPair.notMem_coreTori_of_mem_link h)]
  · obtain ⟨u, hu, h⟩ := P.late_neck θ z
    rw [mem_preimage, h]
    exact iff_of_false (P.ring_notMem_surface θ hu) (S'.neck_notMem_surface _)

/-- The dual surface of the second cobordism. -/
theorem preimage_late_curve : P.late ⁻¹' P.curve = S'.curve := by
  refine ext (forall_of_pieces S' (fun s y hy => ?_) fun θ z => ?_)
  · rw [mem_preimage, P.late_body s y hy,
      P.body_mem_curve_iff (mem_unslit_of_notMem (D.mapsTo_uncut hy)), S'.body_mem_curve_iff s hy]
    exact D.symm.cut_mem_curve_iff y hy
  · obtain ⟨u, hu, h⟩ := P.late_neck θ z
    rw [mem_preimage, h, P.ring_mem_curve_iff θ hu, S'.neck_mem_curve_iff]
    rfl

end Double

end FarTopology.Excision.TorusExcision
