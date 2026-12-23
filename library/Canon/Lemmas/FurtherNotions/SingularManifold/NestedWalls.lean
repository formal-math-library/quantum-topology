import Canon.Lemmas.FurtherNotions.SingularManifold.Distance
import Canon.Lemmas.FurtherNotions.SingularManifold.WallSlides

/-!
# The cones inside the cones, moved off the walls

On a wall inside a link a point is given by the point beneath it and a point of the link there.
Small radial coordinates of these two change it in the same coordinates: off the walls because all
three give one point of the manifold with singularities, where the distances are these coordinates,
and on the walls by continuity.  So the cones inside the cones are those of the points moved off the
walls.

## Main results

* `ConeMaps.CollarSystem.linkWall_update_left`: the coordinates of the point beneath.
* `ConeMaps.CollarSystem.linkWall_update_right`: the coordinates of the point of the link there.
* `ConeMaps.CollarSystem.mapFirst_mem_linkWall`: all of them.
* `ConeMaps.CollarSystem.cone_linkWall`: the cones inside the cones.
-/

open Bundle HigherBord Set Function Filter Topology

open scoped ContDiff Manifold

namespace CobordismSingularities

namespace NestedWalls

/-- A coordinate can be changed before another one is added. -/
theorem update_eq_of_single_add {m c : ℕ} {t τ : ℝ} {p q : ℕ → ℝ} (hm : m ≠ c)
    (h : update (Pi.single m t + p) c τ = Pi.single m t + q) : update p c τ = q := by
  funext d
  have h1 := congrFun h d
  by_cases hd : d = c
  · subst hd
    simpa [hm.symm] using h1
  · simpa [hd] using h1

/-- A function that fixes the next coordinate may be applied to it or not. -/
theorem mapFirst_succ_of_eq {f : ℝ → ℝ} {c : ℕ} {e : ℕ → ℝ} (h : f (e c) = e c) :
    mapFirst f (c + 1) e = mapFirst f c e := by
  rw [mapFirst_succ, h]
  exact update_eq_self_iff.2 (if_neg (lt_irrefl c)).symm

/-- A function with positive values on the positive numbers keeps positive coordinates positive. -/
theorem mapFirst_pos {f : ℝ → ℝ} {c d : ℕ} {e : ℕ → ℝ} (hf : ∀ x, 0 < x → 0 < f x)
    (he : ∀ q < d, 0 < e q) : ∀ q < d, 0 < mapFirst f c e q := by
  intro q hq
  unfold mapFirst
  split_ifs
  exacts [hf _ (he q hq), he q hq]

/-- For `δ = 0` the inverse of `squeeze` on the distances from `a / 2` on, and `0` at `0`; for
`δ > 0` a positive number instead where this is zero at a positive distance. -/
noncomputable def relax (a δ x : ℝ) : ℝ := min x (max (stretch a x) δ)

variable {a δ x : ℝ}

/-- The wall is not moved. -/
theorem relax_zero (h : 0 ≤ δ) : relax a δ 0 = 0 := min_eq_left (le_max_of_le_right h)

/-- Squeezed distances are relaxed to the old ones. -/
theorem relax_squeeze (h : 0 ≤ x) : relax a 0 (squeeze a x) = x := by
  rw [relax, stretch_squeeze, max_eq_left h, min_eq_right]
  exact le_max_left _ _

/-- Relaxed distances are squeezed to the old ones. -/
theorem squeeze_relax (ha : 0 ≤ a) (h : a / 2 ≤ x) : squeeze a (relax a 0 x) = x := by
  have h1 : 0 ≤ stretch a x := le_min (by linarith) (by linarith)
  have h2 : stretch a x ≤ x := min_le_left _ _
  rw [relax, max_eq_left h1, min_eq_right h2, squeeze_stretch]

/-- The relaxed coordinates are continuous in the parameter. -/
theorem continuous_mapFirst_relax {c : ℕ} {e : ℕ → ℝ} :
    Continuous fun δ => mapFirst (relax a δ) c e := by
  refine continuous_pi fun q => ?_
  unfold mapFirst relax
  split_ifs <;> fun_prop

end NestedWalls

open NestedWalls

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]

/-- On a wall inside a link the limit of a family of points is the point over the limits. -/
theorem StructuredSingularityDatum.eq_of_tendsto_linkWall {i : Fin k} {i' : Fin (i : ℕ)}
    {j : Fin ((i' : ℕ) + 1)} {a : (X.bundle i.succ).Base} {ι : Type*} {l : Filter ι} [l.NeBot]
    {g g' q : ι → ℕ → ℝ} {e e' p p' : ℕ → ℝ}
    (h : ∀ᶠ d in l, (((a, (g d, 0)), (g' d, 0)), (q d, 0)) ∈ X.linkWall i i' j)
    (hg : Tendsto g l (𝓝 e)) (hg' : Tendsto g' l (𝓝 e')) (hq : Tendsto q l (𝓝 p'))
    (hw : (((a, (e, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j) : p' = p := by
  obtain ⟨α, rfl⟩ := (X.bundle i.succ).exists_frame a
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  have hm : ∀ {e e' p : ℕ → ℝ}, (((α.proj, (e, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j →
      ((e, (t, ExtSimplex.vertex 0)), e') ∈
        (X.shorter i i.isLt.le).pullback (X.linkTuple i α) 0 i' j ∧
      (p, (t, ExtSimplex.vertex 0)) = (X.shorter i i.isLt.le).wallMap (X.linkTuple i α) 0 i' j
        ((e, (t, ExtSimplex.vertex 0)), e') := fun {e e' p} hw =>
    of_mem_walls (w := ((((e, (t, ExtSimplex.vertex 0)), (0, 0)), (e', 0)), (p, 0)))
      ⟨ht _, fun d hd => ⟨hh d hd, rfl⟩, hw⟩
  obtain ⟨h1, h2⟩ := hm hw
  have h3 := (continuousOn_wallMap _ h1).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨(hg.prodMk_nhds tendsto_const_nhds).prodMk_nhds hg', h.mono fun d hd => (hm hd).1⟩)
  rw [← h2] at h3
  refine tendsto_nhds_unique hq (((continuous_fst.tendsto _).comp h3).congr' ?_)
  filter_upwards [h] with d hd
  exact (congrArg Prod.fst (hm hd).2).symm

namespace ConeMaps

variable {S : ConeMaps X M}

/-- Off the other walls a point of a wall inside a link gives a point of `M` on two cones. -/
theorem IsSingularManifold.exists_cone_of_mem_linkWall (hS : S.IsSingularManifold) {i : Fin k}
    {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)} {s : S.Stratum i.succ} {e e' p : ℕ → ℝ}
    (hw : (((S.label s, (e, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j)
    (he : ∀ q < (i : ℕ) - (i' + 1), 0 < e q) (he' : ∀ q < (i' : ℕ) - j, 0 < e' q) {r t : ℝ}
    (h0 : 0 < r) (hr : r < S.width s) (ht0 : 0 < t) (ht : t < S.width s) :
    ∃ x ∈ S.openLinkPoints i i'.succ, ∃ (y : S.Stratum (i'.castLE i.isLt.le).succ),
      ∃ x' ∈ S.openLinkPoints (i'.castLE i.isLt.le) j,
      ∃ x'' ∈ S.openLinkPoints i (j.castLE (Nat.succ_le_succ i'.isLt.le)),
      ∃ z : S.Stratum (linkCodim (i := i'.castLE i.isLt.le) j),
        x.1 = (e, s) ∧ x'.1 = (e', y) ∧ x''.1 = (Pi.single (radialCoord i i') t + p, s) ∧
        y.1 = S.cone i (r, .mk i'.succ x) ∧ z.1 = S.cone (i'.castLE i.isLt.le) (t, .mk j x') ∧
        z.1 = S.cone i (r, .mk _ x'') := by
  obtain ⟨-, -, b, hb, hbe⟩ := StructuredSingularityDatum.of_mem_linkWall hw
  have hx : (⟨(e, s), hb.mem_linkVectors⟩ : S.linkPoints i i'.succ) ∈
      S.openLinkPoints i i'.succ := fun i'' hi'' => by
    have : (i' : ℕ) + 1 ≤ i'' := hi''
    exact (he _ (by have := i''.isLt; simp only [radialCoord]; omega)).ne'
  let y : S.Stratum (i'.castLE i.isLt.le).succ :=
    ⟨S.cone i (r, .mk i'.succ ⟨(e, s), hb.mem_linkVectors⟩),
      hS.codim_cone i i'.succ _ r hx h0 hr⟩
  have hyw : S.width y = S.width s :=
    hS.width_cone i (r, .mk i'.succ ⟨(e, s), hb.mem_linkVectors⟩) ⟨h0.le, hr⟩
  obtain ⟨h', H⟩ := hS.nested i i' j s e e' p hb.mem_linkVectors hx hw r t h0 hr ht0.le ht
  obtain ⟨h1, h2⟩ := H y rfl
  have hx' : (⟨(e', y), h1⟩ : S.linkPoints (i'.castLE i.isLt.le) j) ∈
      S.openLinkPoints (i'.castLE i.isLt.le) j := fun i'' hi'' =>
    (he' _ (by have := i''.isLt; simp only [radialCoord, Fin.val_castLE] at this ⊢; omega)).ne'
  let z : S.Stratum (linkCodim (i := i'.castLE i.isLt.le) j) :=
    ⟨_, hS.codim_cone (i'.castLE i.isLt.le) j _ t hx' ht0 (ht.trans_eq hyw.symm)⟩
  exact ⟨_, hx, y, _, hx', _, hS.mem_openLinkPoints (x := ⟨_, h'⟩) h0 hr (h2 ▸ z.2), z, rfl, rfl,
    rfl, rfl, rfl, h2⟩

namespace CollarSystem

variable (C : S.CollarSystem) (hS : S.IsSingularManifold) {i : Fin k} {i' : Fin (i : ℕ)}
  {j : Fin ((i' : ℕ) + 1)} {s : S.Stratum i.succ} {e e' p : ℕ → ℝ}

include hS

/-- Off the walls a small radial coordinate of the point beneath a point of a wall inside a link can
be changed. -/
theorem linkWall_update_left (hw : (((S.label s, (e, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j)
    (he : ∀ q < (i : ℕ) - (i' + 1), 0 < e q) (he' : ∀ q < (i' : ℕ) - j, 0 < e' q)
    {i'' : Fin (i : ℕ)} (hi : i' < i'') (hlt : e (radialCoord i i'') < 4 * C.a) {τ : ℝ}
    (h0 : 0 < τ) (hτ : τ < 4 * C.a) :
    (((S.label s, (update e (radialCoord i i'') τ, 0)), (e', 0)),
      (update p (radialCoord i i'') τ, 0)) ∈ X.linkWall i i' j := by
  have ha := C.pos
  have ha4 : C.a < 4 * C.a := by linarith
  have hwd : ∀ {x : M} {r : ℝ}, r < 4 * C.a → r < S.width x := fun h => h.trans (C.lt_width _)
  have hpe := (StructuredSingularityDatum.of_mem_linkWall hw).2.1
  obtain ⟨⟨_, hxm⟩, hx, y, ⟨_, hxm'⟩, hx', ⟨_, hxm''⟩, hx'', z, rfl, rfl, rfl, hy, hz, hz'⟩ :=
    hS.exists_cone_of_mem_linkWall hw he he' ha (hwd ha4) ha (hwd ha4)
  have hlt' : (i' : ℕ) < i'' := hi
  have hj : (j : ℕ) ≤ i'' := (Nat.lt_succ_iff.1 j.isLt).trans hlt'.le
  have hne : radialCoord i i' ≠ radialCoord i i'' := by
    have := i''.isLt
    simp only [radialCoord]
    omega
  have e1 : (Pi.single (radialCoord i i') C.a + p : ℕ → ℝ) (radialCoord i i'') =
      e (radialCoord i i'') := by
    rw [← hpe, indicator_of_mem ((ConeSpace.radialCoord_mem_stratumCoords_iff i'' _).2 hlt')]
    simp [hne.symm]
  -- both points on the cones of the stratum of codimension `i'' + 1`
  let d : Fin k := i''.castLE i.isLt.le
  obtain ⟨h4, h5⟩ := C.height_link i d (i'.castLE i.isLt.le).succ hlt' i''.isLt _ hx C.a ha ha4 y hy
  obtain ⟨m1, h6⟩ := (h5 hlt).1 τ h0 hτ
  have h7 : C.height d (i'.castLE i.isLt.le).succ y < 4 * C.a := by
    rw [h4]
    exact min_lt_of_left_lt hlt
  have hρ := C.height_pos d (i'.castLE i.isLt.le).succ y
  obtain ⟨x₂, hx₂, h8⟩ := C.exists_cone d (i'.castLE i.isLt.le).succ hlt' y h7
  have h9 := C.slide_eq (i := d) (j := (i'.castLE i.isLt.le).succ) hlt' hx₂ hρ h7 h0 hτ h8
  obtain ⟨q, hq⟩ := (hS.hasLinkLabel (y := y) hx₂ hρ (hwd h7) h8).exists_mem_linkWall
    (i' := (⟨i', hi⟩ : Fin (d : ℕ))) hxm'
  obtain ⟨m2, H⟩ := hS.nested d ⟨i', hi⟩ j x₂.1.2 x₂.1.1 e' q x₂.2 hx₂ hq _ C.a hρ (hwd h7) ha.le
    (hwd ha4)
  obtain ⟨m3, h10⟩ := H y h8
  obtain ⟨m4, H'⟩ := hS.nested d ⟨i', hi⟩ j x₂.1.2 x₂.1.1 e' q x₂.2 hx₂ hq τ C.a h0 (hwd hτ) ha.le
    (hwd ha4)
  obtain ⟨m5, h11⟩ := H' _ h9
  have h12 : z.1 = S.cone d (_, .mk _ ⟨_, m2⟩) := hz.trans h10
  have hx₃ := hS.mem_openLinkPoints (x := ⟨_, m2⟩) hρ (hwd h7) (h12 ▸ z.2)
  have h13 := C.slide_eq (i := d) (j := linkCodim (i := i'.castLE i.isLt.le) j) hj hx₃ hρ h7 h0 hτ
    h12
  -- the same at the new distance, on the cones of the stratum of codimension `i + 1`
  obtain ⟨m6, h14⟩ := ((C.height_link i d (linkCodim (i := i'.castLE i.isLt.le) j) hj i''.isLt _
    hx'' C.a ha ha4 z hz').2 (e1.trans_lt hlt)).1 τ h0 hτ
  have hx₁ := update_mem_openLinkPoints hx h0 m1
  obtain ⟨p', hp'⟩ := (hS.hasLinkLabel hx₁ ha (hwd ha4) h6).exists_mem_linkWall m5
  obtain ⟨m7, H₁⟩ := hS.nested i i' j s _ e' p' m1 hx₁ hp' C.a C.a ha (hwd ha4) ha.le (hwd ha4)
  obtain ⟨m8, h15⟩ := H₁ _ h6
  have h16 := (hS.eq_of_cone_mk_eq (update_mem_openLinkPoints hx'' h0 m6) ha (hwd ha4) ha.le
    (hwd ha4) (h14.symm.trans (h13.trans (h11.symm.trans h15)))).2
  rw [update_eq_of_single_add hne (congrArg (fun x => x.1.1) h16)]
  exact hp'

/-- Off the walls the small radial coordinates of the point of the link beneath a point of a wall
inside a link are those of this point, and can be changed. -/
theorem linkWall_update_right (hw : (((S.label s, (e, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j)
    (he : ∀ q < (i : ℕ) - (i' + 1), 0 < e q) (he' : ∀ q < (i' : ℕ) - j, 0 < e' q)
    {i'' : Fin (i' : ℕ)} (hj : (j : ℕ) ≤ i'') :
    min (p (radialCoord i i'')) (4 * C.a) = min (e' (radialCoord i' i'')) (4 * C.a) ∧
      (e' (radialCoord i' i'') < 4 * C.a → ∀ τ, 0 < τ → τ < 4 * C.a →
        (((S.label s, (e, 0)), (update e' (radialCoord i' i'') τ, 0)),
          (update p (radialCoord i i'') τ, 0)) ∈ X.linkWall i i' j) := by
  have ha := C.pos
  have ha4 : C.a < 4 * C.a := by linarith
  have hwd : ∀ {x : M} {r : ℝ}, r < 4 * C.a → r < S.width x := fun h => h.trans (C.lt_width _)
  obtain ⟨⟨_, hxm⟩, hx, y, ⟨_, hxm'⟩, hx', ⟨_, hxm''⟩, hx'', z, rfl, rfl, rfl, hy, hz, hz'⟩ :=
    hS.exists_cone_of_mem_linkWall hw he he' ha (hwd ha4) ha (hwd ha4)
  have hne : radialCoord i i' ≠ radialCoord i i'' := by
    have := i''.isLt
    simp only [radialCoord]
    omega
  have e1 : (Pi.single (radialCoord i i') C.a + p : ℕ → ℝ) (radialCoord i i'') =
      p (radialCoord i i'') := by simp [hne.symm]
  let d : Fin k := (i''.castLE i'.isLt.le).castLE i.isLt.le
  obtain ⟨h4, h5⟩ := C.height_link (i'.castLE i.isLt.le) d
    (linkCodim (i := i'.castLE i.isLt.le) j) hj i''.isLt _ hx' C.a ha ha4 z hz
  obtain ⟨h6, h7⟩ := C.height_link i d (linkCodim (i := i'.castLE i.isLt.le) j) hj
    (i''.isLt.trans i'.isLt) _ hx'' C.a ha ha4 z hz'
  have h8 : min (p (radialCoord i i'')) (4 * C.a) = min (e' (radialCoord i' i'')) (4 * C.a) := by
    rw [← e1]
    exact h6.symm.trans h4
  refine ⟨h8, fun hlt τ h0 hτ => ?_⟩
  have hlt' : (Pi.single (radialCoord i i') C.a + p : ℕ → ℝ) (radialCoord i i'') < 4 * C.a := by
    rw [min_eq_left hlt.le] at h8
    rw [e1]
    exact (min_lt_iff.1 (h8.trans_lt hlt)).resolve_right (lt_irrefl _)
  obtain ⟨m1, h9⟩ := (h5 hlt).1 τ h0 hτ
  obtain ⟨m2, h10⟩ := (h7 hlt').1 τ h0 hτ
  obtain ⟨q, hq⟩ := (hS.hasLinkLabel hx ha (hwd ha4) hy).exists_mem_linkWall m1
  obtain ⟨m3, H⟩ := hS.nested i i' j s e _ q hxm hx hq C.a C.a ha (hwd ha4) ha.le (hwd ha4)
  obtain ⟨m4, h11⟩ := H y hy
  have h12 := (hS.eq_of_cone_mk_eq (update_mem_openLinkPoints hx'' h0 m2) ha (hwd ha4) ha.le
    (hwd ha4) (h10.symm.trans (h9.trans h11))).2
  rw [update_eq_of_single_add hne (congrArg (fun x => x.1.1) h12)]
  exact hq

/-- Off the walls the small radial coordinates of a point of a wall inside a link, of the point
beneath and of the point of the link there can all be changed in the same way. -/
theorem mapFirst_mem_linkWall {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf : ∀ x, 0 < x → 0 < f x)
    (hf1 : ∀ x < 4 * C.a, f x < 4 * C.a) (hf4 : ∀ x, 4 * C.a ≤ x → f x = x)
    (hw : (((S.label s, (e, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j)
    (he : ∀ q < (i : ℕ) - (i' + 1), 0 < e q) (he' : ∀ q < (i' : ℕ) - j, 0 < e' q) {c : ℕ}
    (hc : c ≤ i - j) : (((S.label s, (mapFirst f c e, 0)), (mapFirst f (c - (i - i')) e', 0)),
      (mapFirst f c p, 0)) ∈ X.linkWall i i' j := by
  induction c with
  | zero => simpa only [mapFirst_zero, Nat.zero_sub] using hw
  | succ c ih =>
    replace ih := ih (by omega)
    obtain ⟨hp0, hpe, -⟩ := StructuredSingularityDatum.of_mem_linkWall hw
    have he1 := mapFirst_pos (c := c) hf he
    have he1' := mapFirst_pos (c := c - (i - i')) hf he'
    have hi := i'.isLt
    have hv : ∀ (d : ℕ) (e : ℕ → ℝ), mapFirst f d e d = e d := fun d e => if_neg (lt_irrefl d)
    rcases lt_or_ge c (i - (i' + 1)) with h | h
    · have hec : p c = e c := by
        rw [← hpe]
        exact (indicator_of_mem (show c ∈ stratumCoords i (i' + 1) from Or.inl h) p).symm
      rw [show c + 1 - (i - i') = c - (i - i') by omega]
      rcases lt_or_ge (e c) (4 * C.a) with h4 | h4
      · have := C.linkWall_update_left hS ih he1 he1' (i'' := ⟨i - 1 - c, by omega⟩)
          (Fin.lt_def.2 (by simp only; omega)) (τ := f (e c))
        rw [show radialCoord i ((⟨i - 1 - c, by omega⟩ : Fin (i : ℕ)) : ℕ) = c by
          simp only [radialCoord]; omega] at this
        rw [mapFirst_succ, mapFirst_succ, hec]
        exact this ((hv c e).trans_lt h4) (hf _ (he c h)) (hf1 _ h4)
      · rwa [mapFirst_succ_of_eq (hf4 _ h4), mapFirst_succ_of_eq (hf4 _ (hec ▸ h4))]
    · have hec : e c = 0 := by
        rw [← hpe]
        refine indicator_of_notMem ?_ p
        rintro (h1 | h1) <;> omega
      have hec' : f (e c) = e c := by rw [hec, hf0]
      rcases h.eq_or_lt with rfl | h
      · have hpc : p (i - (i' + 1)) = 0 := hp0
        rw [show (i : ℕ) - (i' + 1) + 1 - (i - i') = i - (i' + 1) - (i - i') by omega,
          mapFirst_succ_of_eq hec', mapFirst_succ_of_eq (by rw [hpc, hf0])]
        exact ih
      · obtain ⟨h1, h2⟩ := C.linkWall_update_right hS ih he1 he1' (i'' := ⟨i - 1 - c, by omega⟩)
          (by simp only; omega)
        rw [show radialCoord i ((⟨i - 1 - c, by omega⟩ : Fin (i' : ℕ)) : ℕ) = c by
          simp only [radialCoord]; omega, show radialCoord i'
            ((⟨i - 1 - c, by omega⟩ : Fin (i' : ℕ)) : ℕ) = c - (i - i') by
          simp only [radialCoord]; omega] at h1 h2
        simp only [hv] at h1 h2
        rw [mapFirst_succ_of_eq hec', show c + 1 - (i - i') = c - (i - i') + 1 by omega]
        rcases lt_or_ge (e' (c - (i - i'))) (4 * C.a) with h4 | h4
        · rw [min_eq_left h4.le] at h1
          rw [min_eq_left ((min_lt_iff.1 (h1.trans_lt h4)).resolve_right (lt_irrefl _)).le] at h1
          rw [mapFirst_succ, mapFirst_succ, h1]
          exact h2 h4 _ (hf _ (he' _ (by omega))) (hf1 _ h4)
        · rw [min_eq_right h4, min_eq_right_iff] at h1
          rwa [mapFirst_succ_of_eq (hf4 _ h4), mapFirst_succ_of_eq (hf4 _ h1)]

omit hS in
/-- Moving a point of a link off the walls does not change its label. -/
theorem hasLinkLabel_offWalls {j : Fin ((i : ℕ) + 1)} {b : (X.bundle (linkCodim j)).Base}
    (h : X.HasLinkLabel i j (S.label s) e b) :
    X.HasLinkLabel i j (S.label s) (C.offWalls (i - j) e) b := by
  obtain ⟨⟨⟨⟨e, u⟩, r, ⟨a, v⟩⟩, z⟩, hz, h1, rfl, rfl⟩ := id h
  obtain rfl : a = S.label s := h1
  obtain ⟨w, hw⟩ := S.exists_frame_eq s v
  rw [← hw] at hz
  exact ⟨_, (C.offWalls_mem_link (j := linkCodim j) (Nat.lt_succ_iff.1 j.isLt) fun q hq =>
    nonneg_of_mem_linkVectors h.mem_linkVectors hq).2 hz, S.proj_frame s w, rfl, rfl⟩

omit hS in
/-- A point moved off the walls is relaxed to the old point. -/
theorem mapFirst_relax_offWalls {c d : ℕ} (h : c ≤ d) (he : ∀ q < c, 0 ≤ e q)
    (he0 : ∀ q, c ≤ q → q < d → e q = 0) :
    mapFirst (relax C.a 0) d (C.offWalls c e) = e := by
  funext q
  unfold mapFirst offWalls mapFirst
  split_ifs with h1 h2 h2
  · exact relax_squeeze (he q h2)
  · rw [he0 q (not_lt.1 h2) h1, relax_zero le_rfl]
  · omega
  · rfl

/-- The cones inside the cones, for points moved off the walls. -/
theorem cone_linkWall (hp : (((S.label s, (e, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j) {r t : ℝ}
    (h0 : 0 < r) (hr : r < 4 * C.a) (ht0 : 0 ≤ t) (ht : t < C.a)
    {y : S.Stratum (i'.castLE i.isLt.le).succ}
    (hq : (C.offWalls (i - i'.succ) e, s) ∈ S.linkPoints i i'.succ)
    (hy : y.1 = S.cone i (r, .mk i'.succ ⟨_, hq⟩)) :
    ∃ h h', S.cone (i'.castLE i.isLt.le)
        (squeeze C.a t, .mk j ⟨(C.offWalls (i' - j) e', y), h⟩) =
      S.cone i (r, .mk (j.castLE (Nat.succ_le_succ i'.isLt.le))
        ⟨(C.offWalls (i - j) (Pi.single (radialCoord i i') t + p), s), h'⟩) := by
  have ha := C.pos
  have hi := i'.isLt
  have hj := j.isLt
  have hwd : ∀ {x : M} {r : ℝ}, r < 4 * C.a → r < S.width x := fun h => h.trans (C.lt_width _)
  have hsq := half_le_squeeze (a := C.a) ht0
  have hsq4 : squeeze C.a t < 4 * C.a := (squeeze_lt ht).trans (by linarith)
  obtain ⟨hp0, hpe, b, hb, hbe⟩ := StructuredSingularityDatum.of_mem_linkWall hp
  have he : ∀ q < (i : ℕ) - (i' + 1), 0 ≤ e q := fun q hq =>
    nonneg_of_mem_linkVectors hb.mem_linkVectors hq
  have he' : ∀ q < (i' : ℕ) - j, 0 ≤ e' q := fun q hq => nonneg_of_mem_linkVectors hbe hq
  have hoff : ∀ {c : ℕ} {e : ℕ → ℝ}, (∀ q < c, 0 ≤ e q) → ∀ q < c, C.a / 2 ≤ C.offWalls c e q :=
    fun {c e} he q hq => by
      rw [offWalls, mapFirst, if_pos hq]
      exact half_le_squeeze (he q hq)
  have hpos := fun q hq => (half_pos ha).trans_le (hoff he q hq)
  have hpos' := fun q hq => (half_pos ha).trans_le (hoff he' q hq)
  have hx := C.offWalls_mem_openLinkPoints (j := (i'.castLE i.isLt.le).succ) i'.isLt he hq
  -- the point of the wall over the points moved off the walls
  have hb' := C.hasLinkLabel_offWalls hb
  obtain rfl : b = S.label y := hb'.unique (hS.hasLinkLabel hx h0 (hwd hr) hy)
  obtain ⟨b', hbe'⟩ := StructuredSingularityDatum.exists_hasLinkLabel hbe
  obtain ⟨p₁, hp₁⟩ := hb'.exists_mem_linkWall (C.hasLinkLabel_offWalls hbe').mem_linkVectors
  obtain ⟨hp0₁, hpe₁, -⟩ := StructuredSingularityDatum.of_mem_linkWall hp₁
  obtain ⟨h', H⟩ := hS.nested i i' j s _ _ p₁ hq hx hp₁ r _ h0 (hwd hr) (by linarith) (hwd hsq4)
  obtain ⟨h, hc⟩ := H y hy
  -- moved back it is the given one
  have e1 : mapFirst (relax C.a 0) (i - j) (C.offWalls (i - i'.succ) e) = e :=
    C.mapFirst_relax_offWalls (by rw [Fin.val_succ]; omega) he fun q h1 h2 => by
      rw [← hpe]
      refine indicator_of_notMem ?_ p
      rw [Fin.val_succ] at h1
      rintro (h3 | h3) <;> omega
  have e2 : mapFirst (relax C.a 0) (i - j - (i - i')) (C.offWalls (i' - j) e') = e' :=
    C.mapFirst_relax_offWalls (by omega) he' fun q h1 h2 => by omega
  have hlim : ∀ {c : ℕ} {e : ℕ → ℝ}, Tendsto (fun δ => mapFirst (relax C.a δ) c e) (𝓝[>] 0)
      (𝓝 (mapFirst (relax C.a 0) c e)) := fun {c e} =>
    (continuous_mapFirst_relax.tendsto 0).mono_left nhdsWithin_le_nhds
  have key : mapFirst (relax C.a 0) (i - j) p₁ = p := by
    refine StructuredSingularityDatum.eq_of_tendsto_linkWall ?_ (e1 ▸ hlim) (e2 ▸ hlim) hlim hp
    filter_upwards [Ioo_mem_nhdsGT ha] with δ hδ
    exact C.mapFirst_mem_linkWall hS (relax_zero hδ.1.le)
      (fun x hx => lt_min hx (lt_max_of_lt_right hδ.1)) (fun x hx => min_lt_of_left_lt hx)
      (fun x hx => by
        rw [relax, stretch_of_le (by linarith), max_eq_left (by linarith [hδ.2]), min_self])
      hp₁ hpos hpos' le_rfl
  refine ⟨h, ?_⟩
  have hpt : Pi.single (radialCoord i i') (squeeze C.a t) + p₁ =
      C.offWalls (i - j) (Pi.single (radialCoord i i') t + p) := by
    funext q
    rw [offWalls, mapFirst, Pi.add_apply, Pi.add_apply]
    by_cases hm : q = radialCoord i i'
    · subst hm
      rw [if_pos (by simp only [radialCoord]; omega), hp0, hp0₁]
      simp
    rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hm, zero_add, zero_add]
    have hkq := congrFun key q
    unfold mapFirst at hkq
    split_ifs at hkq ⊢ with h1
    · rw [← hkq, squeeze_relax ha.le]
      rcases lt_or_ge q (i - (i' + 1)) with h2 | h2
      · refine (hoff he q h2).trans_eq ?_
        rw [← Fin.val_succ, ← hpe₁]
        exact indicator_of_mem (show q ∈ stratumCoords i (i' + 1) from Or.inl h2) p₁
      · unfold radialCoord at hm
        have h3 := (C.linkWall_update_right hS hp₁ hpos hpos' (i'' := ⟨i - 1 - q, by omega⟩)
          (by simp only; omega)).1
        rw [show radialCoord i ((⟨i - 1 - q, by omega⟩ : Fin (i' : ℕ)) : ℕ) = q by
          simp only [radialCoord]; omega] at h3
        refine le_trans (le_min (hoff he' _ ?_) (by linarith)) (h3.symm.trans_le (min_le_left _ _))
        simp only [radialCoord]
        omega
    · exact hkq
  rw [← hpt]
  exact ⟨h', hc⟩

end CollarSystem

end ConeMaps

end CobordismSingularities
