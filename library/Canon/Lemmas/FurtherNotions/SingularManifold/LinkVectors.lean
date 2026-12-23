import Canon.Lemmas.FurtherNotions.SingularManifold.Distance
import Canon.Lemmas.FurtherNotions.SingularManifold.LinkCollar
import Canon.Lemmas.FurtherNotions.SingularManifold.LinkLabels
import Canon.Lemmas.FurtherNotions.SingularManifold.LinkSlides

/-!
# The vectors of the links near their walls

Near a wall inside a link a tangent vector of the link has a radial component.  On the cone over the
link it is the differential of the distance from the less deep stratum.

## Main results

* `ConeMaps.CollarSystem.mfderiv_height_link`: the radial component is the differential of the
  distance, and can be changed.
-/

open Bundle HigherBord Set Function

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

/-- The vectors of a wall inside a link have no radial component. -/
theorem StructuredSingularityDatum.snd_radialCoord_of_mem_linkWall {i : Fin k} {i' : Fin (i : ℕ)}
    {j : Fin ((i' : ℕ) + 1)} {a : (X.bundle i.succ).Base} {q q' p : PointVector}
    (h : (((a, q), q'), p) ∈ X.linkWall i i' j) : p.2 (radialCoord i i') = 0 := by
  obtain ⟨α, rfl⟩ := (X.bundle i.succ).exists_frame a
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  have hm : (((((q.1, (t, ExtSimplex.vertex 0)), (q.2, 0)), q'), p) : WallGraph n 0) ∈
      (X.linkTuple i α).walls i' j 0 := ⟨ht _, fun d hd => ⟨hh d hd, rfl⟩, h⟩
  obtain ⟨ι, hW, -, -, hproj, -⟩ := (X.linkTuple i α).2.2.2.1 i' j 0
  change _ ∈ (X.linkTuple i α).1.2.2 i' j 0 at hm
  rw [hW] at hm
  obtain ⟨s, hs, he⟩ := hm
  have h1 := (hproj s hs).2.2.2
  rwa [show ι s = p from congrArg Prod.snd he] at h1

namespace ConeMaps.CollarSystem

/-- On a cone over a point of a link near a wall the differential of the distance from the less
deep stratum is the radial component of the vector of the link, which can be changed. -/
theorem mfderiv_height_link (hS : S.IsSingularManifold) (C : S.CollarSystem) {i i' : Fin k}
    {j : Fin (k + 1)} (h : (j : ℕ) ≤ i') (hi : i' < i)
    {x : S.linkPoints i (linkIdx (h.trans hi.le))} (hx : x ∈ S.openLinkPoints i _)
    (hx4 : x.1.1 (radialCoord i i') < 4 * C.a) {r : ℝ} (h0 : 0 < r) (hr : r < 4 * C.a)
    {y : S.Stratum j} (hy : y.1 = S.cone i (r, .mk (linkIdx (h.trans hi.le)) x)) {u : ℕ → ℝ} {b : ℝ}
    {v : TangentSpace (𝓡 (n - (i.succ : ℕ))) x.1.2} {w : TangentSpace (𝓡 (n - (j : ℕ))) y}
    (hw : (((x.1.1, u), (b, S.frame i.succ ⟨x.1.2, v⟩)), S.frame j ⟨y, w⟩) ∈
      X.link i (linkIdx (h.trans hi.le))) :
    mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (C.height i' j) y w = u (radialCoord i i') ∧
    ∀ c : ℝ, (((x.1.1, Function.update u (radialCoord i i') c), (b, S.frame i.succ ⟨x.1.2, v⟩)),
        S.frame j (tangentMap (𝓘(ℝ).prod (𝓡 (n - (j : ℕ)))) (𝓡 (n - (j : ℕ))) (C.slide i' j)
          ⟨(C.height i' j y, y), (c, w)⟩)) ∈ X.link i (linkIdx (h.trans hi.le)) := by
  have ha := C.pos
  let d : Fin (i : ℕ) := ⟨i', hi⟩
  let l : Fin ((d : ℕ) + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  set c₀ := radialCoord i i' with hc₀
  have hadd : ∀ {f : ℕ → ℝ}, f c₀ = 0 → ∀ s t : ℝ,
      update (Pi.single c₀ s + f) c₀ t = Pi.single c₀ t + f := fun {f} hf s t => funext fun e => by
    by_cases he : e = c₀
    · simp [he, hf]
    · simp [he]
  have hnn : 0 ≤ x.1.1 c₀ := StructuredSingularityDatum.radialCoord_nonneg (i' := d) x.2 h
  obtain ⟨U, ε, -, hU, hε, H⟩ := X.exists_forall_mem_link_iff i (S.label x.1.2)
  obtain ⟨t, ht0, htε, ht4⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t < 4 * C.a := by
    obtain ⟨t, h1, h2⟩ := exists_between (lt_min hε (by positivity : 0 < 4 * C.a))
    exact ⟨t, h1, lt_min_iff.1 h2⟩
  have hv := S.proj_frame x.1.2 v
  obtain ⟨q, q', p, y', a, b', h2, h3, hwall, ha0, h4⟩ := (H d l (update x.1.1 c₀ t, u) b
    (S.frame i.succ ⟨x.1.2, v⟩) (S.frame j ⟨y, w⟩) (hv ▸ hU)
      ((update_self c₀ t x.1.1).trans_lt htε)).1
        (C.link_update i _ x.1.2 x.1.1 u b v _ hw d h hx4 t ht0.le ht4)
  have h5 : update x.1.1 c₀ t = Pi.single c₀ a + p.1 := congrArg Prod.fst h4
  obtain rfl : u = Pi.single c₀ b' + p.2 := congrArg Prod.snd h4
  have hw0 := StructuredSingularityDatum.zero_mem_linkWall hwall
  obtain ⟨hp0, hind, -⟩ := StructuredSingularityDatum.of_mem_linkWall hw0
  replace hp0 : p.1 c₀ = 0 := hp0
  have hp0' : p.2 c₀ = 0 := StructuredSingularityDatum.snd_radialCoord_of_mem_linkWall hwall
  rw [hv] at hw0
  -- the point of the link, moved by its radial coordinate
  have hx1 : x.1.1 = Pi.single c₀ (x.1.1 c₀) + p.1 := by
    rw [← hadd hp0 a, ← h5, update_idem, update_eq_self]
  have hq1 : (stratumCoords i (d.succ : ℕ)).indicator x.1.1 = q.1 := by
    rw [← hind, hx1]
    funext e
    by_cases he : e ∈ stratumCoords i ((i' : ℕ) + 1)
    · have hne : e ≠ c₀ := by
        rintro rfl
        exact Nat.not_succ_le_self _ ((ConeSpace.radialCoord_mem_stratumCoords_iff d _).1 he)
      simp [indicator_of_mem he, hne, d]
    · simp [indicator_of_notMem he, d]
  have hs : (q.1, x.1.2) ∈ S.linkPoints i d.succ := by
    have := X.zero_vector_mem_linkVectors i d.succ (e := q) ⟨_, h2, rfl⟩
    rwa [hv] at this
  have hso : (⟨(q.1, x.1.2), hs⟩ : S.linkPoints i d.succ) ∈ S.openLinkPoints i d.succ := by
    have := indicator_mem_openLinkPoints (j' := d.succ) (Fin.le_def.2 (h.trans (Nat.le_succ _))) hx
      (hq1 ▸ hs)
    simpa only [hq1] using this
  -- the point of the less deep stratum, and its vector
  let y₁ : S.Stratum i'.succ := ⟨S.cone i (r, .mk d.succ ⟨(q.1, x.1.2), hs⟩),
    hS.codim_cone i d.succ _ r hso h0 (hr.trans (C.lt_width _))⟩
  obtain ⟨w₁, hw₁, -⟩ := C.frame_cone i i'.succ hi ⟨x.1.2⟩ _ hso r h0 hr y₁ rfl q.2 b v y' h2
  obtain ⟨hp, hn⟩ := hS.nested i d l x.1.2 q.1 q'.1 p.1 hs hso hw0 r (x.1.1 c₀) h0
    (hr.trans (C.lt_width _)) hnn (hx4.trans (C.lt_width _))
  obtain ⟨he', hc⟩ := hn y₁ rfl
  have hy' : y.1 = S.cone i' (x.1.1 c₀, .mk (linkIdx h) ⟨(q'.1, y₁), he'⟩) := by
    refine (hy.trans ?_).trans hc.symm
    congr 3
    exact Subtype.ext (Prod.ext hx1 rfl)
  have hpos : 0 < x.1.1 c₀ := lt_of_le_of_ne hnn (hx d h).symm
  have hxo : (⟨(q'.1, y₁), he'⟩ : S.linkPoints i' (linkIdx h)) ∈ S.openLinkPoints i' (linkIdx h) :=
    hS.mem_openLinkPoints hpos (hx4.trans (C.lt_width _)) ((congrArg S.codim hy').symm.trans y.2)
  rw [← hw₁] at h3
  obtain ⟨w₂, h6, h7, -⟩ := C.frame_cone i' j h ⟨y₁⟩ _ hxo _ hpos hx4 y hy' q'.2 b' w₁ _ h3
  obtain rfl := S.frame_injective y h6
  refine ⟨h7.trans ?_, fun c => ?_⟩
  · rw [Pi.add_apply, Pi.single_eq_same, hp0', add_zero]
  · have h8 := C.frame_slide_link h hS hxo hpos hx4 hy' h3 (C.height_pos i' j y)
      ((C.height_eq h hxo hpos hx4 hy').trans_lt hx4) c
    have h9 := C.link_update i _ x.1.2 _ _ b v _ ((H d l (update x.1.1 c₀ t, Pi.single c₀ c + p.2) b
      (S.frame i.succ ⟨x.1.2, v⟩) _ (hv ▸ hU) ((update_self c₀ t x.1.1).trans_lt htε)).2
        ⟨q, q', p, _, a, c, hw₁ ▸ h2, h8, hwall, ha0, Prod.ext h5 rfl⟩) d h
          ((update_self c₀ t x.1.1).trans_lt ht4) (x.1.1 c₀) hnn hx4
    rwa [update_idem, update_eq_self, ← hadd hp0' b' c] at h9

end ConeMaps.CollarSystem

end CobordismSingularities
