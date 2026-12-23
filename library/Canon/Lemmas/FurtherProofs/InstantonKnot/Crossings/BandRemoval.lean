/-
A circle closure of a link closes up the link that is left when a band is removed.
-/
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClass

/-!
# Bands and circle closures

Let the exterior of a link be a part of the exterior of another one, the rest being a band: a pair
of pants times the circle.  The band can be added to the product which closes up the second link, so
every circle closure of the second link is one of the first.

## Main definitions

* `FurtherProofs.InstantonKnot.IsBandRemoval`: the exterior of a link is what is left of the
  exterior of another one when a band is removed.

## Main results

* `FurtherProofs.InstantonKnot.IsCircleClosure.exists_of_isBandRemoval`: the closure.
-/

open scoped Manifold ContDiff Topology
open Set Function Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An open part of a connected set stays connected when ends are cut off along connected
collars. -/
theorem isPreconnected_of_collars {X ι : Type*} [TopologicalSpace X] {P Q : Set X} (hP : IsOpen P)
    (hPQ : P ⊆ Q) (hQ : IsPreconnected Q) {E : ι → Set X} (hE : ∀ i, IsOpen (E i))
    (hcover : Q ⊆ P ∪ ⋃ i, E i) (hd : Pairwise (Disjoint on E))
    (hcollar : ∀ i, IsPreconnected (E i ∩ P)) : IsPreconnected P := by
  intro u v hu hv huv hPu hPv
  by_contra hne
  have hboth : ∀ x ∈ P, x ∈ u → x ∈ v → False := fun x hx h h' => hne ⟨x, hx, h, h'⟩
  have hside : ∀ i, ¬ E i ∩ P ⊆ u → E i ∩ P ⊆ v := fun i hi =>
    (isPreconnected_iff_subset_of_disjoint.1 (hcollar i) u v hu hv
      (inter_subset_right.trans huv) (eq_empty_of_forall_notMem fun x hx =>
        hboth x hx.1.2 hx.2.1 hx.2.2)).resolve_left hi
  have hcov : Q ⊆ (P ∩ u ∪ ⋃ i : {i // E i ∩ P ⊆ u}, E i) ∪
      (P ∩ v ∪ ⋃ i : {i // ¬ E i ∩ P ⊆ u}, E i) := fun x hx => by
    rcases hcover hx with h | h
    · exact (huv h).imp (fun h' => Or.inl ⟨h, h'⟩) fun h' => Or.inl ⟨h, h'⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      by_cases hiu : E i ∩ P ⊆ u
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨i, hiu⟩, hi⟩))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨i, hiu⟩, hi⟩))
  obtain ⟨x, -, hxU, hxV⟩ := hQ _ _
    ((hP.inter hu).union (isOpen_iUnion fun i : {i // E i ∩ P ⊆ u} => hE i))
    ((hP.inter hv).union (isOpen_iUnion fun i : {i // ¬ E i ∩ P ⊆ u} => hE i)) hcov
    (hPu.imp fun x hx => ⟨hPQ hx.1, Or.inl hx⟩) (hPv.imp fun x hx => ⟨hPQ hx.1, Or.inl hx⟩)
  rcases hxU with hxu | hxi <;> rcases hxV with hxv | hxj
  · exact hboth x hxu.1 hxu.2 hxv.2
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hxj
    exact hboth x hxu.1 hxu.2 (hside j j.2 ⟨hj, hxu.1⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hxi
    exact hboth x hxv.1 (i.2 ⟨hi, hxv.1⟩) hxv.2
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hxi
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxj
    exact disjoint_left.1 (hd fun e : i.1 = j.1 => j.2 (e ▸ i.2)) hi hj

/-- A closed set that does not separate an open part in which it lies does not separate the
whole. -/
theorem isConnected_diff_of_isOpen {X : Type*} [TopologicalSpace X] {P Q R : Set X}
    (hP : IsPreconnected P) (hQ : IsOpen Q) (hQP : Q ⊆ P) (hR : IsClosed R) (hRQ : P ∩ R ⊆ Q)
    (h : IsConnected (Q \ R)) : IsConnected (P \ R) := by
  refine ⟨h.nonempty.mono (sdiff_subset_sdiff_left hQP), ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → P \ R ⊆ u ∪ v → P \ R ∩ (u ∩ v) = ∅ →
      Q \ R ⊆ u → P \ R ⊆ u := fun u v hu hv huv hd hQu x hx => by
    by_contra hxu
    obtain ⟨y, hy, hyu, hyv, hyR⟩ := hP (u ∪ Q) (v \ R) (hu.union hQ) (hv.sdiff hR)
      (fun y hy => by
        by_cases hyR : y ∈ R
        · exact Or.inl (Or.inr (hRQ ⟨hy, hyR⟩))
        · exact (huv ⟨hy, hyR⟩).imp Or.inl fun h => ⟨h, hyR⟩)
      (h.nonempty.imp fun y hy => ⟨hQP hy.1, Or.inr hy.1⟩)
      ⟨x, hx.1, (huv hx).resolve_left hxu, hx.2⟩
    exact eq_empty_iff_forall_notMem.1 hd y
      ⟨⟨hy, hyR⟩, hyu.elim id fun h' => hQu ⟨h', hyR⟩, hyv⟩
  intro u v hu hv huv hd
  exact (isPreconnected_iff_subset_of_disjoint.1 h.isPreconnected u v hu hv
    ((sdiff_subset_sdiff_left hQP).trans huv) (subset_empty_iff.1 (hd ▸
      inter_subset_inter_left _ (sdiff_subset_sdiff_left hQP)))).imp (key u v hu hv huv hd)
    (key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd))

/-- The collar of an end in coordinates is connected. -/
private theorem isPreconnected_collar : IsPreconnected {p : ℝ × ℂ | p.2 ≠ 0 ∧ ‖p.2‖ < 1} := by
  have e : {p : ℝ × ℂ | p.2 ≠ 0 ∧ ‖p.2‖ < 1} =
      (fun q : ℝ × (ℝ × ℝ) => (q.1, (q.2.1 : ℂ) * Complex.exp (q.2.2 * Complex.I))) ''
        (univ ×ˢ Ioo 0 1 ×ˢ univ) := by
    ext ⟨t, w⟩
    constructor
    · rintro ⟨hw, hw1⟩
      exact ⟨(t, ‖w‖, Complex.arg w), ⟨mem_univ _, ⟨norm_pos_iff.2 hw, hw1⟩, mem_univ _⟩,
        Prod.ext rfl (Complex.norm_mul_exp_arg_mul_I w)⟩
    · rintro ⟨⟨t', r, θ⟩, ⟨-, ⟨hr0, hr1⟩, -⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') (Complex.exp_ne_zero _), ?_⟩
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
  rw [e]
  exact (isPreconnected_univ.prod (isPreconnected_Ioo.prod isPreconnected_univ)).image _
    (by fun_prop)

/-- An open set goes to an open one where a map is a local diffeomorphism. -/
private theorem isOpen_image {X Z : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {f : X → Z} {U : Set X} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) : IsOpen (f '' U) :=
  isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, e⟩ =>
    e ▸ (hf x hx).map_nhds_eq' ▸ Filter.image_mem_map (hU.mem_nhds hx)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {n m : ℕ}
  {L₀ : Link (𝓡 3) M n} {L' : Link (𝓡 3) Y m}

/-- The map `g` makes the exterior of `L₀` what is left of the exterior of `L'` when the band `D` is
removed.  The rotation `rot` turns the band; the discs across `L'` perhaps backwards. -/
structure IsBandRemoval (o : Manifold.Orientation (𝓡 3) M) (T₀ : Tube L₀)
    (oY : Manifold.Orientation (𝓡 3) Y) (T₁ : Tube L') (g : M → Y) (D : Set Y)
    (rot : Circle → Y → Y) : Prop where
  injOn : InjOn g L₀.carrierᶜ
  mapsTo : MapsTo g L₀.carrierᶜ L'.carrierᶜ
  isLocalDiffeomorphAt : ∀ x ∉ L₀.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x
  preservesAt : ∀ x ∉ L₀.carrier, o.PreservesAt oY g x
  mapsTo_exterior : MapsTo g T₀.exterior T₁.exterior
  isOpen : IsOpen D
  isConnected : IsConnected D
  subset : D ⊆ L'.carrierᶜ
  isFreeCircleAction : IsFreeCircleAction rot D
  exterior_subset : T₁.exterior ⊆ D ∪ g '' T₀.exterior
  rot_mem : ∀ c, ∀ y ∈ D, y ∈ g '' T₀.exterior → rot c y ∈ g '' T₀.exterior
  exists_eq : ∀ x ∉ L₀.carrier, g x ∈ D → ∃ i t w, T₀ i (t, w) = x
  old : ∀ i, (∀ t (w : ℂ), w ≠ 0 → g (T₀ i (t, w)) ∈ D ∧
      ∀ c : Circle, rot c (g (T₀ i (t, w))) = g (T₀ i (t, c * w))) ∨
    ∃ j, ∀ t (w : ℂ), w ≠ 0 → g (T₀ i (t, w)) = T₁ j (t, w) ∧ T₁ j (t, w) ∉ D
  old_mem : ∃ i, g (T₀ i (0, 1)) ∈ D
  new_mem : ∃ j, T₁ j (0, 1 / 2) ∈ D
  new : ∀ j, (∃ flip : Bool, ∀ t (w : ℂ), w ≠ 0 → T₁ j (t, w) ∈ D ∧
      ∀ c : Circle, rot c (T₁ j (t, w)) = T₁ j (t, ((if flip then c⁻¹ else c : Circle) : ℂ) * w)) ∨
    ∀ t (w : ℂ), w ≠ 0 → T₁ j (t, w) ∉ D

variable {o : Manifold.Orientation (𝓡 3) M} {T₀ : Tube L₀} {oY : Manifold.Orientation (𝓡 3) Y}
  {T₁ : Tube L'} {g : M → Y} {D : Set Y} {rot : Circle → Y → Y} {A : Marked} {incl : Y → A.Y}
  {act : Circle → A.Y → A.Y}

/-- The rotation turns the discs across the new link forwards, since the grading surface of a
closure meets all meridians in the same direction. -/
theorem IsBandRemoval.rot_apply (hb : IsBandRemoval o T₀ oY T₁ g D rot)
    (hc : IsCircleClosure oY T₁ A incl act)
    (hmer : ∀ i, SameClassOn univ (fun c : Circle => (c : ℂ))
      fun c => A.grading (incl (g (T₀ i (0, c / 2))))) {j : Fin m} {t : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hD : T₁ j (t, w) ∈ D) (c : Circle) : rot c (T₁ j (t, w)) = T₁ j (t, c * w) := by
  rcases hb.new j with ⟨flip, h⟩ | h
  swap
  · exact absurd hD (h t w hw)
  cases flip
  · exact (h t w hw).2 c
  exfalso
  have h2 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  obtain ⟨i, hi⟩ := hb.old_mem
  have hold := (hb.old i).resolve_right fun ⟨j, hj⟩ =>
    (hj 0 1 one_ne_zero).2 ((hj 0 1 one_ne_zero).1 ▸ hi)
  have hθ : ContinuousOn (fun y => A.grading (incl y)) D := fun y hy =>
    ((A.contMDiff_grading.continuous.continuousAt).comp
      (hc.isLocalDiffeomorphAt y (hb.subset hy)).contMDiffAt.continuousAt).continuousWithinAt
  have h3 := hb.isFreeCircleAction.sameClassOn_orbit hb.isOpen hb.isConnected hθ
    (fun y _ => A.norm_grading _) (hold 0 _ h2).1 (h 0 _ h2).1
  have h4 : SameClassOn univ (fun c : Circle => (c : ℂ))
      fun c : Circle => ((c⁻¹ : Circle) : ℂ) := by
    refine SameClassOn.trans ?_ (h3.trans ?_)
    · convert hmer i using 3 with c
      rw [(hold 0 _ h2).2 c, mul_one_div]
    · have h5 : SameClassOn univ
          (fun c : Circle => A.grading (incl (T₁ j (0, ((c⁻¹ : Circle) : ℂ) / 2))))
          fun c : Circle => ((c⁻¹ : Circle) : ℂ) :=
        ((hc.grading_incl j).comp (g := fun c : Circle => c⁻¹) (t := univ)
          continuous_inv.continuousOn (mapsTo_univ _ _)).symm
      convert h5 using 3 with c
      rw [(h 0 _ h2).2 c, if_pos rfl, mul_one_div]
  have h5 := (sameClassOn_circle_iff (f := .id Circle) (g := ⟨fun c => c⁻¹, continuous_inv⟩)).1 h4
  rw [Circle.degree_id, show (⟨fun c => c⁻¹, continuous_inv⟩ : C(Circle, Circle)) =
    ⟨fun c => c ^ (-1 : ℤ), continuous_zpow _⟩ from ContinuousMap.ext fun c => by simp,
    Circle.degree_zpow] at h5
  norm_num at h5

/-- **A circle closure of a link closes up what is left when a band is removed.** -/
theorem IsCircleClosure.exists_of_isBandRemoval [CompactSpace M] [CompactSpace Y]
    (hc : IsCircleClosure oY T₁ A incl act) (hb : IsBandRemoval o T₀ oY T₁ g D rot)
    (hmer : ∀ i, SameClassOn univ (fun c : Circle => (c : ℂ))
      fun c => A.grading (incl (g (T₀ i (0, c / 2))))) :
    ∃ act₀, IsCircleClosure o T₀ A (incl ∘ g) act₀ := by
  classical
  have hcarrier : T₁.exterior ⊆ L'.carrierᶜ := fun y hy hyL => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hyL
    rw [← T₁.core, T₁.apply_mem_exterior_iff, norm_zero] at hy
    exact absurd hy (by norm_num)
  have hne : ∀ {j t w}, T₁ j (t, w) ∈ D → w ≠ 0 := fun {j t w} h hw =>
    hb.subset h (mem_iUnion.2 ⟨j, t, by rw [hw, T₁.core]⟩)
  have hrotf := hb.isFreeCircleAction
  have hext : IsClosed (incl '' T₁.exterior) := by
    refine (T₁.isClosed_exterior.isCompact.image_of_continuousOn fun y hy => ?_).isClosed
    exact (hc.isLocalDiffeomorphAt y (hcarrier hy)).contMDiffAt.continuousAt.continuousWithinAt
  have hDi : ∀ y ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ incl y := fun y hy =>
    hc.isLocalDiffeomorphAt y (hb.subset hy)
  -- the rotation of the band in the closed manifold, and the two actions together
  obtain ⟨rot', hrot', hrot'e⟩ := exists_isFreeCircleAction_image (J := 𝓡 3) hb.isOpen
    hb.isConnected.nonempty hrotf.mapsTo hrotf.one hrotf.mul hrotf.free hrotf.contMDiffOn hDi
    (hc.injOn.mono hb.subset)
  let act₀ : Circle → A.Y → A.Y := fun c z => if z ∈ incl '' D then rot' c z else act c z
  have hDact : ∀ c, ∀ y ∈ D, act₀ c (incl y) = incl (rot c y) := fun c y hy =>
    (if_pos ⟨y, hy, rfl⟩).trans (hrot'e c y hy)
  have hagree : ∀ c, ∀ z ∈ (incl '' T₁.exterior)ᶜ, act₀ c z = act c z := fun c z hz => by
    by_cases hzD : z ∈ incl '' D
    · obtain ⟨y, hy, rfl⟩ := hzD
      obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1
        (not_not.1 fun h : y ∉ T₁.openTube => hz ⟨y, h, rfl⟩)
      rw [hDact c _ hy, hb.rot_apply hc hmer (hne hy) hy,
        hc.act_incl c j t w (hne hy) (mem_ball_zero_iff.1 hw)]
    · exact if_neg hzD
  have hunion : IsFreeCircleAction act₀ (incl '' D ∪ (incl '' T₁.exterior)ᶜ) :=
    hrot'.union hc.isFreeCircleAction (isOpen_image hb.isOpen hDi) hext.isOpen_compl
      (fun c z hz => if_pos hz) hagree
  -- the part that closes up the old link
  have hsub : incl '' (g '' T₀.exterior) ⊆ incl '' T₁.exterior :=
    image_mono hb.mapsTo_exterior.image_subset
  have hgc : g '' T₀.exterior ⊆ L'.carrierᶜ := hb.mapsTo_exterior.image_subset.trans hcarrier
  have hP : (incl '' (g '' T₀.exterior))ᶜ ⊆ incl '' D ∪ (incl '' T₁.exterior)ᶜ := fun z hz => by
    by_contra h
    rw [mem_union, not_or, notMem_compl_iff] at h
    obtain ⟨hzD, y, hy, rfl⟩ := h
    exact (hb.exterior_subset hy).elim (fun h' => hzD ⟨y, h', rfl⟩) fun h' => hz ⟨y, h', rfl⟩
  have hback : ∀ c, ∀ y ∈ D, rot c⁻¹ (rot c y) = y := fun c y hy => by
    rw [← hrotf.mul _ _ y hy, inv_mul_cancel, hrotf.one y hy]
  have hmaps : ∀ c, MapsTo (act₀ c) (incl '' (g '' T₀.exterior))ᶜ
      (incl '' (g '' T₀.exterior))ᶜ := fun c z hz hmem => by
    rcases hP hz with ⟨y, hy, rfl⟩ | h
    · rw [hDact c y hy] at hmem
      obtain ⟨y', hy', e⟩ := hmem
      have hcy := hrotf.mapsTo c hy
      obtain rfl := hc.injOn (hgc hy') (hb.subset hcy) e
      exact hz ⟨y, hback c y hy ▸ hb.rot_mem c⁻¹ _ hcy hy', rfl⟩
    · rw [hagree c z h] at hmem
      exact hc.isFreeCircleAction.mapsTo c h (hsub hmem)
  have himage : (incl ∘ g) '' T₀.exterior = incl '' (g '' T₀.exterior) := image_comp _ _ _
  refine ⟨act₀, hc.injOn.comp hb.injOn hb.mapsTo, fun x hx => ?_, fun x hx => ?_,
    himage ▸ hunion.mono hP hmaps, himage ▸ isConnected_diff_of_isOpen ?_ hext.isOpen_compl
      (compl_subset_compl.2 hsub) (isClosed_singleton.preimage A.contMDiff_surface.continuous)
      (fun z hz => ?_) hc.isConnected_diff, fun c i t w hw hw1 => ?_,
    fun x hx => hc.surface_incl _ (hb.mapsTo_exterior hx), himage ▸ fun c z hz => ?_,
    hc.isConnected_surface, hc.genus, hmer⟩
  · exact (hb.isLocalDiffeomorphAt x hx).comp (𝓡 3) A.Y (hc.isLocalDiffeomorphAt _ (hb.mapsTo hx))
  · exact Manifold.Orientation.PreservesAt.comp (g := incl) (hc.preservesAt _ (hb.mapsTo hx))
      (hb.preservesAt x hx)
      ((hc.isLocalDiffeomorphAt _ (hb.mapsTo hx)).contMDiffAt.mdifferentiableAt (by simp))
      ((hb.isLocalDiffeomorphAt x hx).contMDiffAt.mdifferentiableAt (by simp))
  · have hgd : ∀ x ∉ L₀.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (incl ∘ g) x := fun x hx =>
      (hb.isLocalDiffeomorphAt x hx).comp (𝓡 3) A.Y (hc.isLocalDiffeomorphAt _ (hb.mapsTo hx))
    have hgi : InjOn (incl ∘ g) L₀.carrierᶜ := hc.injOn.comp hb.injOn hb.mapsTo
    have hw0 : ∀ {i t w}, w ≠ 0 ↔ T₀ i (t, w) ∉ L₀.carrier := fun {i t w} => by
      refine ⟨fun hw h => ?_, fun h hw => h (mem_iUnion.2 ⟨i, t, by rw [hw, T₀.core]⟩)⟩
      obtain ⟨j, s, h⟩ := mem_iUnion.1 h
      rw [← T₀.core] at h
      exact hw (T₀.injective h).2.1.symm
    have hext₀ : T₀.exterior ⊆ L₀.carrierᶜ := fun x hx hxL => by
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxL
      rw [← T₀.core, T₀.apply_mem_exterior_iff, norm_zero] at hx
      exact absurd hx (by norm_num)
    let ι := {i : Fin n // ∀ t (w : ℂ), w ≠ 0 → g (T₀ i (t, w)) ∈ D}
    refine isPreconnected_of_collars (ι := ι)
      (E := fun i => (incl ∘ g) '' (T₀ i.1 '' {p | p.2 ≠ 0})) ?_ hP ?_ (fun i => ?_)
      (fun z hz => ?_) (fun i j hij => ?_) fun i => ?_
    · rw [← image_comp]
      exact (T₀.isClosed_exterior.isCompact.image_of_continuousOn fun x hx =>
        (hgd x (hext₀ hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed.isOpen_compl
    · obtain ⟨j, hj⟩ := hb.new_mem
      refine IsPreconnected.union (incl (T₁ j (0, 1 / 2))) ⟨_, hj, rfl⟩ ?_
        (hb.isConnected.isPreconnected.image _ fun y hy =>
          (hDi y hy).contMDiffAt.continuousAt.continuousWithinAt) hc.isConnected.isPreconnected
      rintro ⟨y, hy, e⟩
      rw [hc.injOn (hcarrier hy) (hb.subset hj) e, T₁.apply_mem_exterior_iff] at hy
      norm_num at hy
    · refine isOpen_image (T₀.isOpenMap _ _ (isOpen_ne_fun continuous_snd continuous_const)) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hgd _ (hw0.1 hp)
    · by_cases hz0 : z ∈ (incl '' (g '' T₀.exterior))ᶜ
      · exact Or.inl hz0
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := not_not.1 hz0
      obtain ⟨y, hy, e⟩ := hz.resolve_right fun h => h (hsub ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
      obtain rfl := hc.injOn (hb.subset hy) (hb.mapsTo (hext₀ hx)) e
      obtain ⟨i, t, w, rfl⟩ := hb.exists_eq x (hext₀ hx) hy
      have hi := (hb.old i).resolve_right fun ⟨j, hj⟩ =>
        (hj t w (hw0.2 (hext₀ hx))).2 ((hj t w (hw0.2 (hext₀ hx))).1 ▸ hy)
      exact Or.inr (mem_iUnion.2 ⟨⟨i, fun t w hw => (hi t w hw).1⟩, _, ⟨_, hw0.2 (hext₀ hx), rfl⟩,
        rfl⟩)
    · refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, e⟩
      exact hij (Subtype.ext (T₀.injective (hgi (hw0.1 hq) (hw0.1 hp) e)).1.symm)
    · have e : (incl ∘ g) '' (T₀ i.1 '' {p | p.2 ≠ 0}) ∩ (incl '' (g '' T₀.exterior))ᶜ =
          (incl ∘ g) '' (T₀ i.1 '' {p | p.2 ≠ 0 ∧ ‖p.2‖ < 1}) := by
        ext z
        constructor
        · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, h⟩
          refine ⟨_, ⟨p, ⟨hp, ?_⟩, rfl⟩, rfl⟩
          exact not_le.1 fun h' => h ⟨_, ⟨_, T₀.apply_mem_exterior_iff.2 h', rfl⟩, rfl⟩
        · rintro ⟨_, ⟨p, ⟨hp, hp1⟩, rfl⟩, rfl⟩
          refine ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
          rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
          rw [hgi (hext₀ hx) (hw0.1 hp) e] at hx
          exact absurd (T₀.apply_mem_exterior_iff.1 hx) (not_le.2 hp1)
      rw [e]
      refine (isPreconnected_collar.image _ (T₀.continuous _).continuousOn).image _ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (hgd _ (hw0.1 hp.1)).contMDiffAt.continuousAt.continuousWithinAt
  · rintro ⟨y, hy, rfl⟩
    exact absurd ((hc.surface_incl y hy).symm.trans hz.2) (by norm_num)
  · rcases hb.old i with h | ⟨j, hj⟩
    · exact (hDact c _ (h t w hw).1).trans (congrArg incl ((h t w hw).2 c))
    · have hcw : (c : ℂ) * w ≠ 0 := mul_ne_zero (Circle.coe_ne_zero c) hw
      show act₀ c (incl (g (T₀ i (t, w)))) = incl (g (T₀ i (t, c * w)))
      rw [(hj t w hw).1, (hj t _ hcw).1, hagree c _ ?_, hc.act_incl c j t w hw hw1]
      rintro ⟨y, hy, e⟩
      have hwL : T₁ j (t, w) ∉ L'.carrier := fun h => by
        obtain ⟨j', t', h'⟩ := mem_iUnion.1 h
        rw [← T₁.core] at h'
        exact hw (T₁.injective h').2.1.symm
      obtain rfl := hc.injOn (hcarrier hy) hwL e
      exact absurd (T₁.apply_mem_exterior_iff.1 hy) (not_le.2 hw1)
  · by_cases hzP : z ∈ (incl '' T₁.exterior)ᶜ
    · rw [hagree c z hzP, hc.surface_act c z hzP]
    obtain ⟨y, hy, rfl⟩ := (hP hz).resolve_right hzP
    have hyT : y ∈ T₁.exterior := by
      obtain ⟨y', hy', e⟩ := not_not.1 hzP
      exact hc.injOn (hcarrier hy') (hb.subset hy) e ▸ hy'
    rw [hDact c y hy, hc.surface_incl y hyT, hc.surface_incl]
    by_contra h
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 (not_not.1 h)
    have hcy : T₁ j (t, w) ∈ D := e ▸ hrotf.mapsTo c hy
    have e' := hb.rot_apply hc hmer (hne hcy) hcy c⁻¹
    rw [e, hback c y hy] at e'
    rw [e', T₁.apply_mem_exterior_iff, norm_mul, Circle.norm_coe, one_mul] at hyT
    exact absurd hyT (not_le.2 (mem_ball_zero_iff.1 hw))

end FurtherProofs.InstantonKnot
