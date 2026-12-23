/-
Maps of nodal curves extended by given discs at the marked points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.NodalLimit
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Pieces

/-!
# Discs at the marked points

A map that shows a nodal curve nearly within nodal marked data leaves out a disc at each marked
point.  If near circles round these discs it is given by other embedded discs with the marked
points, then it is extended by them, since a circle has only one side with the marked point.

## Main results

* `StableMappingClass.Moduli.image_ball_eq_compl`: the two discs bounded by a circle agree.
* `StableMappingClass.Moduli.NodalCurve.IsNearlyWithinBy.exists_eqOn_discs`: the extended map.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- Let `f` map a connected open set without the part `W` to a space without `A`, where `V` is open
with its boundary in `A`.  If `f` maps the boundary of `W` to `V`, it maps everything to `V`. -/
theorem mem_of_isPreconnected {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {O W : Set Z}
    {V A : Set Y} {f : Z → Y} (hO : IsOpen O) (hOc : IsPreconnected O) (hW : IsOpen W)
    (hV : IsOpen V) (hVA : IsClosed (V ∪ A)) (hf : ∀ v ∈ O \ W, ContinuousAt f v)
    (hfA : ∀ v ∈ O \ W, f v ∉ A) (hfr : ∀ v ∈ O \ W, v ∈ closure W → f v ∈ V)
    (hne : (O ∩ W).Nonempty) : ∀ v ∈ O \ W, f v ∈ V := by
  intro v hv
  by_contra hvV
  have hP : IsOpen {v ∈ O | v ∈ W ∨ f v ∈ V} := isOpen_iff_mem_nhds.2 fun x hx => by
    refine inter_mem (hO.mem_nhds hx.1) ?_
    by_cases hxW : x ∈ W
    · exact mem_of_superset (hW.mem_nhds hxW) fun _ => .inl
    · exact mem_of_superset ((hf x ⟨hx.1, hxW⟩).preimage_mem_nhds
        (hV.mem_nhds (hx.2.resolve_left hxW))) fun _ => .inr
  have hQ : IsOpen {v ∈ O | v ∉ closure W ∧ f v ∉ V ∪ A} := isOpen_iff_mem_nhds.2 fun x hx =>
    inter_mem (hO.mem_nhds hx.1) (inter_mem (isClosed_closure.isOpen_compl.mem_nhds hx.2.1)
      ((hf x ⟨hx.1, fun h => hx.2.1 (subset_closure h)⟩).preimage_mem_nhds
        (hVA.isOpen_compl.mem_nhds hx.2.2)))
  have hQm : ∀ x ∈ O, x ∉ W → f x ∉ V → x ∈ {v ∈ O | v ∉ closure W ∧ f v ∉ V ∪ A} :=
    fun x hx hxW hxV => ⟨hx, fun h => hxV (hfr x ⟨hx, hxW⟩ h),
      fun h => h.elim hxV (hfA x ⟨hx, hxW⟩)⟩
  obtain ⟨x, -, ⟨-, hx⟩, -, hx1, hx2⟩ := hOc _ _ hP hQ
    (fun x hx => (em (x ∈ W ∨ f x ∈ V)).imp (fun h => ⟨hx, h⟩) fun h =>
      hQm x hx (fun h' => h (.inl h')) fun h' => h (.inr h'))
    (hne.imp fun x hx => ⟨hx.1, hx.1, .inl hx.2⟩) ⟨v, hv.1, hQm v hv.1 hv.2 hvV⟩
  exact hx.elim (fun h => hx1 (subset_closure h)) fun h => hx2 (.inl h)

/-- A connected set that misses the boundary of an open set and meets the set lies in it. -/
theorem subset_of_isPreconnected {Y : Type*} [TopologicalSpace Y] {V A N : Set Y} (hV : IsOpen V)
    (hVA : IsClosed (V ∪ A)) (hN : IsPreconnected N) (hd : Disjoint N A) (hne : (N ∩ V).Nonempty) :
    N ⊆ V := fun y hy => by
  by_contra hyV
  obtain ⟨x, hx, hxV, hx'⟩ := hN V (V ∪ A)ᶜ hV hVA.isOpen_compl
    (fun x hx => (em (x ∈ V)).imp_right fun h h' => h'.elim h (disjoint_left.1 hd hx)) hne
    ⟨y, hy, fun h => h.elim hyV (disjoint_left.1 hd hy)⟩
  exact hx' (.inl hxV)

/-- **A disc and a cap.**  Let `h` embed the compact set `K` and leave out the disc `cap` and the
set `M`.  If near a circle in `K` round the inner boundary of `cap` it is, in the disc `D`, another
embedded disc `E` with a point of `cap`, then `E` fills up the inside of the circle. -/
theorem image_ball_eq_compl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [T2Space Y]
    {h : X → Y} {K U W rim : Set X} {cap M : Set Y} {D : ℂ → X} {E : ℂ → Y} {s t : ℝ}
    (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K) (hh : ContinuousOn h U) (hinj : InjOn h U)
    (hst : s < t) (hD : ContinuousOn D (ball 0 t)) (hDi : InjOn D (ball 0 t))
    (hDo : IsOpen (D '' ball 0 s)) (hE : ContinuousOn E (ball 0 t)) (hEi : InjOn E (ball 0 t))
    (hEo : IsOpen (E '' ball 0 s)) (hW : IsOpen W) (hWD : W ⊆ D '' ball 0 s) (hWne : W.Nonempty)
    (hDK : D '' ball 0 t ⊆ K ∪ W) (hWr : K ∩ closure W ⊆ rim) (hrim : rim ⊆ K ∩ D '' ball 0 s)
    (hKW : Disjoint K W) (hcap : IsClosed cap) (hcapc : IsPreconnected cap)
    (hcapK : cap ∩ h '' K = h '' rim) (hM : IsClosed M) (hMcap : Disjoint M cap)
    (hMD : Disjoint M (h '' (K ∩ D '' ball 0 t))) (hcov : h '' K ∪ M ∪ cap = univ)
    (h0 : (cap ∩ E '' ball 0 s).Nonempty) (hDE : ∀ u, s ≤ ‖u‖ → ‖u‖ < t → h (D u) = E u) :
    E '' ball 0 s = (h '' (K \ D '' ball 0 s) ∪ M)ᶜ := by
  have hball : ball (0 : ℂ) s ⊆ ball 0 t := ball_subset_ball hst.le
  have hcball : closedBall (0 : ℂ) s ⊆ ball 0 t := closedBall_subset_ball hst
  have hsph : sphere (0 : ℂ) s ⊆ ball 0 t := sphere_subset_closedBall.trans hcball
  have hsplit : ball (0 : ℂ) s ∪ sphere 0 s = closedBall 0 s := ball_union_sphere
  have hVA : IsClosed (E '' ball 0 s ∪ E '' sphere 0 s) := by
    rw [← image_union, hsplit]
    exact ((isCompact_closedBall _ _).image_of_continuousOn (hE.mono hcball)).isClosed
  have hout : ∀ u ∈ sphere (0 : ℂ) s, D u ∈ K ∧ D u ∉ D '' ball 0 s ∧ E u = h (D u) := by
    intro u hu
    have h1 : D u ∉ D '' ball 0 s := by
      rintro ⟨v, hv, he⟩
      obtain rfl := hDi (hball hv) (hsph hu) he
      exact (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 hu)
    refine ⟨(hDK ⟨u, hsph hu, rfl⟩).resolve_right fun h => h1 (hWD h), h1, ?_⟩
    exact (hDE u (mem_sphere_zero_iff_norm.1 hu).ge (mem_ball_zero_iff.1 (hsph hu))).symm
  have hcapA : Disjoint cap (E '' sphere 0 s) := by
    rw [disjoint_left]
    rintro _ hy ⟨u, hu, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hout u hu
    obtain ⟨x, hx, he⟩ := hcapK.subset ⟨hy, h3 ▸ mem_image_of_mem h h1⟩
    exact h2 (hinj (hKU (hrim hx).1) (hKU h1) (he.trans h3) ▸ (hrim hx).2)
  have hcapV : cap ⊆ E '' ball 0 s := subset_of_isPreconnected hEo hVA hcapc hcapA h0
  have hin : ∀ v ∈ ball (0 : ℂ) s, D v ∉ W → h (D v) ∈ E '' ball 0 s := by
    have hWo : IsOpen (ball 0 t ∩ D ⁻¹' W) := hD.isOpen_inter_preimage isOpen_ball hW
    have hmem : ∀ v ∈ ball (0 : ℂ) s \ (ball 0 t ∩ D ⁻¹' W), D v ∈ K := fun v hv =>
      (hDK ⟨v, hball hv.1, rfl⟩).resolve_right fun h => hv.2 ⟨hball hv.1, h⟩
    have hDc : ∀ v ∈ ball (0 : ℂ) s, ContinuousAt D v := fun v hv =>
      hD.continuousAt (isOpen_ball.mem_nhds (hball hv))
    refine fun v hv hvW => mem_of_isPreconnected (f := fun v => h (D v)) isOpen_ball
      (convex_ball 0 s).isPreconnected hWo hEo hVA (fun v hv => ?_) (fun v hv => ?_)
      (fun v hv hvc => ?_) ?_ v ⟨hv, fun h => hvW h.2⟩
    · exact ContinuousAt.comp (hh.continuousAt (hU.mem_nhds (hKU (hmem v hv)))) (hDc v hv.1)
    · rintro ⟨u, hu, he⟩
      obtain ⟨h1, h2, h3⟩ := hout u hu
      exact h2 (hinj (hKU h1) (hKU (hmem v hv)) (h3.symm.trans he) ▸ ⟨v, hv.1, rfl⟩)
    · refine hcapV (hcapK.symm.subset ⟨D v, hWr ⟨hmem v hv, ?_⟩, rfl⟩).1
      exact closure_mono (image_subset_iff.2 inter_subset_right)
        (mem_closure_image (hDc v hv.1) hvc)
    · obtain ⟨x, hx⟩ := hWne
      obtain ⟨v, hv, rfl⟩ := hWD hx
      exact ⟨v, hv, hball hv, hx⟩
  have hopen : IsOpen (h '' (K \ D '' ball 0 s) ∪ M)ᶜ :=
    (((hK.diff hDo).image_of_continuousOn (hh.mono (sdiff_subset.trans hKU))).isClosed.union
      hM).isOpen_compl
  have hcapT : cap ⊆ (h '' (K \ D '' ball 0 s) ∪ M)ᶜ := by
    rintro y hy (⟨x, hx, rfl⟩ | hyM)
    · obtain ⟨x', hx', he⟩ := hcapK.subset ⟨hy, mem_image_of_mem h hx.1⟩
      exact hx.2 (hinj (hKU (hrim hx').1) (hKU hx.1) he ▸ (hrim hx').2)
    · exact disjoint_left.1 hMcap hyM hy
  refine Subset.antisymm (subset_of_isPreconnected (A := E '' sphere 0 s) hopen ?_
    ((convex_ball 0 s).isPreconnected.image _ (hE.mono hball)) ?_ ?_) fun y hy => ?_
  · have : (h '' (K \ D '' ball 0 s) ∪ M)ᶜ ∪ E '' sphere 0 s =
        cap ∪ h '' (K ∩ D '' closedBall 0 s) := by
      refine Subset.antisymm (union_subset (fun y hy => ?_) ?_)
        (union_subset (hcapT.trans subset_union_left) ?_)
      · obtain (⟨x, hx, rfl⟩ | hyM) | hyc := hcov.symm.subset (mem_univ y)
        · refine .inr ⟨x, ⟨hx, ?_⟩, rfl⟩
          by_contra hxD
          exact hy (.inl ⟨x, ⟨hx, fun h => hxD (image_mono ball_subset_closedBall h)⟩, rfl⟩)
        · exact (hy (.inr hyM)).elim
        · exact .inl hyc
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨h1, -, h3⟩ := hout u hu
        exact .inr ⟨D u, ⟨h1, u, sphere_subset_closedBall hu, rfl⟩, h3.symm⟩
      · rintro _ ⟨_, ⟨hx, u, hu, rfl⟩, rfl⟩
        rw [← hsplit] at hu
        obtain hu | hu := hu
        · refine .inl ?_
          rintro (⟨x, hx', he⟩ | hM')
          · exact hx'.2 (hinj (hKU hx'.1) (hKU hx) he ▸ ⟨u, hu, rfl⟩)
          · exact disjoint_left.1 hMD hM' ⟨_, ⟨hx, u, hball hu, rfl⟩, rfl⟩
        · exact .inr ⟨u, hu, (hout u hu).2.2⟩
    rw [this]
    refine hcap.union (IsCompact.isClosed ?_)
    exact (hK.inter_right ((isCompact_closedBall _ _).image_of_continuousOn
      (hD.mono hcball)).isClosed).image_of_continuousOn (hh.mono (inter_subset_left.trans hKU))
  · rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    obtain rfl := hEi (hsph hv) (hball hu) he
    exact (mem_ball_zero_iff.1 hu).ne (mem_sphere_zero_iff_norm.1 hv)
  · exact h0.imp fun y hy => ⟨hy.2, hcapT hy.1⟩
  · obtain (⟨x, hx, rfl⟩ | hyM) | hyc := hcov.symm.subset (mem_univ y)
    · by_contra hxV
      refine hy (.inl ⟨x, ⟨hx, ?_⟩, rfl⟩)
      rintro ⟨v, hv, rfl⟩
      exact hxV (hin v hv (disjoint_left.1 hKW hx))
    · exact (hy (.inr hyM)).elim
    · exact hcapV hyc

/-- A map that is, in the parameters of a holomorphic disc, another map of the disc has its
derivative and its dilatation. -/
theorem contMDiffAt_hasDilatationLE_of_disc {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {D : ℂ → X}
    {E : ℂ → Y} {h : X → Y} {u : ℂ} {ε : ℝ} (hD : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω D u)
    (hE : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 E u) (hEd : HasDilatationLE E {u} ε)
    (he : ∀ᶠ v in 𝓝 u, h (D v) = E v) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h (D u) ∧ HasDilatationLE h {D u} ε := by
  obtain ⟨Φ, hu, hΦ⟩ := hD
  rw [hΦ hu]
  refine contMDiffAt_hasDilatationLE_of_coordinates (π := Φ.toOpenPartialHomeomorph)
    (π' := .refl Y) (A := E) (Φ.contMDiffOn_toFun.mdifferentiableOn (by simp))
    mdifferentiableOn_id hu (mem_univ _) hE ?_ hEd
  filter_upwards [he, Φ.open_source.mem_nhds hu] with v hv hvs
  rw [hΦ hvs] at hv
  exact hv

namespace NodalCurve

variable {n : ℕ} {C : NodalCurve n}

/-- A marked disc is compact. -/
theorem IsMarkedDisc.isCompact {A N : Set C.carrier} {p : C.carrier} (hN : C.IsMarkedDisc A p N) :
    IsCompact N := by
  obtain ⟨a, -, rfl, -⟩ := hN
  exact isCompact_range a.continuous

/-- A marked disc is connected. -/
theorem IsMarkedDisc.isPreconnected {A N : Set C.carrier} {p : C.carrier}
    (hN : C.IsMarkedDisc A p N) : IsPreconnected N := by
  obtain ⟨a, -, rfl, -⟩ := hN
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  exact isPreconnected_range a.continuous

/-- A neck is compact. -/
theorem IsNeck.isCompact {A B N : Set C.carrier} (hN : C.IsNeck A B N) : IsCompact N := by
  obtain ⟨a, -, rfl, -⟩ | ⟨p, q, P, Q, -, -, rfl, hP, hQ⟩ := hN
  exacts [isCompact_range a.continuous, hP.isCompact.union hQ.isCompact]

/-- A disc marked by a branch is so without the marked points. -/
theorem IsMarkedDisc.unmarked {A N : Set C.carrier} {p : C.carrier} (hN : C.IsMarkedDisc A p N)
    (hp : p ∈ C.branchSet) : C.unmarked.IsMarkedDisc A p N := by
  obtain ⟨a, ha, haN, haA, hap, hsp⟩ := hN
  refine ⟨a, ha, haN, haA, hap, Subset.antisymm (fun y hy => hsp.subset ⟨hy.1, ?_⟩) ?_⟩
  · exact hy.2.imp id fun ⟨i, _⟩ => i.elim0
  · exact singleton_subset_iff.2 ⟨(hsp.symm.subset rfl).1, .inl hp⟩

/-- A neck is one without the marked points. -/
theorem IsNeck.unmarked {A B N : Set C.carrier} (hN : C.IsNeck A B N) :
    C.unmarked.IsNeck A B N := by
  obtain ⟨a, ha, haN, haA, haB, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, hU, hP, hQ⟩ := hN
  · exact .inl ⟨a, ha, haN, haA, haB, hd.mono_right (union_subset subset_union_left
      (range_subset_iff.2 fun i => i.elim0))⟩
  · have hpq' : p ∈ C.branchSet ∧ q ∈ C.branchSet := by
      obtain ⟨k, hk⟩ := hpq
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
      exacts [⟨⟨(k, false), h1⟩, (k, true), h2⟩, ⟨⟨(k, true), h2⟩, (k, false), h1⟩]
    exact .inr ⟨p, q, P, Q, hpq, hPQ, hU, hP.unmarked hpq'.1, hQ.unmarked hpq'.2⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι : Type*} [Finite ι]
  {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r ε : ℝ} {h : X → C.carrier}
  {D : Fin n → ℂ → X} {E : Fin n → ℂ → C.carrier} {s t : Fin n → ℝ}

/-- **Discs at the marked points.**  Let `h` show a nodal curve nearly within nodal marked data, and
near circles round the marked points be given, in discs `D i`, by other embedded discs `E i` with
the marked points.  Then `h` is extended by these discs. -/
theorem IsNearlyWithinBy.exists_eqOn_discs (hr : 0 < r) (hz : ∀ σ, closedBall 0 r ⊆ (z σ).target)
    (hzd : Pairwise (Disjoint on fun σ => (z σ).symm '' closedBall 0 r))
    (hh : C.IsNearlyWithinBy z r ε h) (hst : ∀ i, s i < t i)
    (hD : ∀ i, ∀ u ∈ ball 0 (t i), IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (D i) u)
    (hDi : ∀ i, InjOn (D i) (ball 0 (t i)))
    (hDd : Pairwise (Disjoint on fun i => D i '' ball 0 (t i)))
    (hDn : ∀ i k, Disjoint (D i '' ball 0 (t i)) ((z (.inl k)).symm '' closedBall 0 r))
    (hDr : ∀ i, (z (.inr i)).symm '' closedBall 0 r ⊆ D i '' ball 0 (s i))
    (hE : ∀ i, ∀ u ∈ ball 0 (t i), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (E i) u)
    (hEd : ∀ i, HasDilatationLE (E i) (ball 0 (t i)) ε) (hEi : ∀ i, InjOn (E i) (ball 0 (t i)))
    (h0 : ∀ i, C.mark i ∈ E i '' ball 0 (s i))
    (hDE : ∀ i u, s i ≤ ‖u‖ → ‖u‖ < t i → h (D i u) = E i u) :
    ∃ h', C.unmarked.IsNearlyWithinBy (Sum.elim (fun k => z (.inl k)) Fin.elim0) r ε h' ∧
      (∀ i, ∀ u ∈ ball 0 (t i), h' (D i u) = E i u) ∧
        ∀ x, (∀ i, x ∉ D i '' ball 0 (s i)) → h' x = h x := by
  classical
  obtain ⟨U, neck, cap, hU, hKU, hc, hinj, hdil, hfree, hneck, hcap, hdisj, hcov⟩ := hh
  set K := core z r
  have hcball : ∀ i, closedBall (0 : ℂ) (s i) ⊆ ball 0 (t i) := fun i =>
    closedBall_subset_ball (hst i)
  have hball : ∀ i, ball (0 : ℂ) (s i) ⊆ ball 0 (t i) := fun i =>
    ball_subset_closedBall.trans (hcball i)
  have hDc : ∀ i, ContinuousOn (D i) (ball 0 (t i)) := fun i u hu =>
    (hD i u hu).contMDiffAt.continuousAt.continuousWithinAt
  have hEc : ∀ i, ContinuousOn (E i) (ball 0 (t i)) := fun i u hu =>
    (hE i u hu).continuousAt.continuousWithinAt
  have hDo : ∀ i, ∀ S ⊆ ball (0 : ℂ) (t i), IsOpen S → IsOpen (D i '' S) := fun i S hS hSo => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    have hl : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω (D i) (ball 0 (t i)) := fun v => hD i v.1 v.2
    rw [← hl.isLocalHomeomorphOn.map_nhds_eq (hS hu)]
    exact image_mem_map (hSo.mem_nhds hu)
  have hEo : ∀ i, IsOpen (E i '' ball 0 (s i)) := fun i => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [← Manifold.map_nhds_eq_of_bijective_mfderiv (hE i u (hball i hu))
      (hEd i u (hball i hu) _ rfl).1]
    exact image_mem_map (isOpen_ball.mem_nhds hu)
  have hDK : ∀ i, D i '' ball 0 (t i) ⊆ K ∪ (z (.inr i)).symm '' ball 0 r := fun i x hx => by
    by_contra hxK
    refine hxK (.inl fun σ hσ => ?_)
    obtain ⟨k⟩ | j := σ
    · exact disjoint_left.1 (hDn i _) hx (image_mono ball_subset_closedBall hσ)
    · by_cases hij : j = i
      · exact hxK (.inr (hij ▸ hσ))
      · exact disjoint_left.1 (hDd hij) (image_mono (hball j)
          (hDr j (image_mono ball_subset_closedBall hσ))) hx
  have hrim : ∀ i, rim (z (.inr i)) r ⊆ D i '' ball 0 (s i) := fun i =>
    (image_mono sphere_subset_closedBall).trans (hDr i)
  have hzo : ∀ σ, ball 0 r ⊆ (z σ).target := fun σ => ball_subset_closedBall.trans (hz σ)
  have hrimK : ∀ σ, rim (z σ) r ⊆ K := by
    rintro σ _ ⟨v, hv, rfl⟩ τ ⟨w, hw, he⟩
    have hv' : v ∈ closedBall 0 r := sphere_subset_closedBall hv
    by_cases hστ : σ = τ
    · subst hστ
      rw [(z σ).symm.injOn (hzo σ hw) (hz σ hv') he] at hw
      exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hv)
    · exact disjoint_left.1 (hzd hστ) ⟨v, hv', rfl⟩ ⟨w, ball_subset_closedBall hw, he⟩
  have hneckK : ∀ k, ∀ x ∈ K, h x ∈ neck k → ∀ i, x ∉ D i '' ball 0 (t i) := by
    intro k x hx hxk i hxi
    obtain ⟨b, hb⟩ : ∃ b, x ∈ rim (z (.inl (k, b))) r := by
      obtain ⟨x', hx', he⟩ | ⟨x', hx', he⟩ := (hneck k).2.subset ⟨hxk, mem_image_of_mem h hx⟩
      exacts [⟨_, hinj (hKU (hrimK _ hx')) (hKU hx) he ▸ hx'⟩,
        ⟨_, hinj (hKU (hrimK _ hx')) (hKU hx) he ▸ hx'⟩]
    exact disjoint_left.1 (hDn i _) hxi (image_mono sphere_subset_closedBall hb)
  have hcapK : ∀ i, ∀ x ∈ K, h x ∈ cap i → x ∈ D i '' ball 0 (s i) := by
    intro i x hx hxi
    obtain ⟨x', hx', he⟩ := (hcap i).2.subset ⟨hxi, mem_image_of_mem h hx⟩
    exact hrim i (hinj (hKU (hrimK _ hx')) (hKU hx) he ▸ hx')
  have hneckcap : ∀ k i, Disjoint (neck k) (cap i) := fun k i => hdisj Sum.inl_ne_inr
  have hcapcap : ∀ i j, i ≠ j → Disjoint (cap i) (cap j) := fun i j hij =>
    hdisj fun he => hij (Sum.inr_injective he)
  have hDsep : ∀ i j x, x ∈ D i '' ball 0 (t i) → x ∈ D j '' ball 0 (t j) → i = j :=
    fun i j x hi hj => by
      by_contra hij
      exact disjoint_left.1 (hDd hij) hi hj
  -- the disc `E i` is the cap with the collar of `h` round it
  have key : ∀ i, E i '' ball 0 (s i) = (h '' (K \ D i '' ball 0 (s i)) ∪
      ((⋃ k, neck k) ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin n)), cap j))ᶜ := fun i => by
    refine image_ball_eq_compl hU hKU (isClosed_core hzo).isCompact hc.continuousOn hinj (hst i)
      (hDc i) (hDi i) (hDo i _ (hball i) isOpen_ball) (hEc i) (hEi i) (hEo i)
      ((z (.inr i)).isOpen_image_symm_of_subset_target isOpen_ball (hzo _))
      ((image_mono ball_subset_closedBall).trans (hDr i))
      ⟨_, 0, mem_ball_self hr, rfl⟩ (hDK i) (rim := rim (z (.inr i)) r) ?_
      (subset_inter (hrimK _) (hrim i)) (disjoint_left.2 fun x hx => hx (.inr i))
      (hcap i).1.isCompact.isClosed (hcap i).1.isPreconnected (hcap i).2 ?_ ?_ ?_ ?_ ?_ (hDE i)
    · rintro x ⟨hxK, hx⟩
      obtain ⟨v, hv, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn
          ((z (.inr i)).continuousOn_symm.mono (hz _))).isClosed hx
      exact ⟨v, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hv)
        (not_lt.1 fun hlt => hxK (.inr i) ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩)), rfl⟩
    · exact (isClosed_iUnion_of_finite fun k => (hneck k).1.isCompact.isClosed).union
        ((toFinite _).isClosed_biUnion fun j _ => (hcap j).1.isCompact.isClosed)
    · exact disjoint_union_left.2 ⟨disjoint_iUnion_left.2 fun k => hneckcap k i,
        disjoint_iUnion₂_left.2 fun j hj => hcapcap j i hj⟩
    · rw [disjoint_right]
      rintro _ ⟨x, ⟨hx, hxD⟩, rfl⟩ (hy | hy)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
        exact hneckK k x hx hk i hxD
      · obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
        exact hj (hDsep j i x (image_mono (hball j) (hcapK j x hx hy)) hxD)
    · refine eq_univ_of_forall fun y => ?_
      obtain (hy | hy) | hy := hcov.symm.subset (mem_univ y)
      · exact .inl (.inl hy)
      · exact .inl (.inr (.inl hy))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        by_cases hij : j = i
        exacts [.inr (hij ▸ hj), .inl (.inr (.inr (mem_biUnion hij hj)))]
    · obtain ⟨a, -, ha, -, hp, -⟩ := (hcap i).1
      exact ⟨C.mark i, ha ▸ hp ▸ mem_range_self _, h0 i⟩
  have hmem : ∀ i, ∀ y ∈ E i '' closedBall 0 (s i),
      y ∈ cap i ∨ ∃ x ∈ K ∩ D i '' closedBall 0 (s i), h x = y := by
    rintro i _ ⟨u, hu, rfl⟩
    obtain hlt | heq := (mem_closedBall_zero_iff.1 hu).lt_or_eq
    · have hy : E i u ∈ E i '' ball 0 (s i) := ⟨u, mem_ball_zero_iff.2 hlt, rfl⟩
      rw [key i] at hy
      obtain (⟨x, hx, he⟩ | hy') | hy' := hcov.symm.subset (mem_univ (E i u))
      · refine .inr ⟨x, ⟨hx, ?_⟩, he⟩
        by_contra hxD
        exact hy (.inl ⟨x, ⟨hx, fun h' => hxD (image_mono ball_subset_closedBall h')⟩, he⟩)
      · exact (hy (.inr (.inl hy'))).elim
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
        by_cases hij : j = i
        exacts [.inl (hij ▸ hj), (hy (.inr (.inr (mem_biUnion hij hj)))).elim]
    · refine .inr ⟨D i u, ⟨(hDK i ⟨u, hcball i hu, rfl⟩).resolve_right fun hW => ?_, u, hu, rfl⟩,
        hDE i u heq.ge (heq.trans_lt (hst i))⟩
      obtain ⟨v, hv, he⟩ := hDr i (image_mono ball_subset_closedBall hW)
      rw [hDi i (hball i hv) (hcball i hu) he] at hv
      exact (mem_ball_zero_iff.1 hv).ne heq
  have hKE : ∀ i, ∀ x ∈ K, h x ∈ E i '' closedBall 0 (s i) → x ∈ D i '' closedBall 0 (s i) := by
    intro i x hx hxE
    obtain hxc | ⟨x', hx', he⟩ := hmem i _ hxE
    · exact image_mono ball_subset_closedBall (hcapK i x hx hxc)
    · exact hinj (hKU hx'.1) (hKU hx) he ▸ hx'.2
  have hEE : ∀ i j y, y ∈ E i '' closedBall 0 (s i) → y ∈ E j '' closedBall 0 (s j) → i = j := by
    intro i j y hi hj
    obtain hyi | ⟨x, hx, rfl⟩ := hmem i y hi
    · obtain hyj | ⟨x, hx, rfl⟩ := hmem j y hj
      · by_contra hij
        exact disjoint_left.1 (hcapcap i j hij) hyi hyj
      · exact hDsep i j x (image_mono (hball i) (hcapK i x hx.1 hyi)) (image_mono (hcball j) hx.2)
    · exact hDsep i j x (image_mono (hcball i) hx.2) (image_mono (hcball j) (hKE j x hx.1 hj))
  -- the map
  obtain ⟨h', hin, hout⟩ : ∃ h' : X → C.carrier, (∀ i, ∀ u ∈ ball 0 (t i), h' (D i u) = E i u) ∧
      ∀ x, (∀ i, x ∉ D i '' ball 0 (s i)) → h' x = h x := by
    let f : X → C.carrier := fun x =>
      if hx : ∃ q : Fin n × ℂ, q.2 ∈ ball 0 (s q.1) ∧ D q.1 q.2 = x then
        E hx.choose.1 hx.choose.2 else h x
    have hf : ∀ x, (∀ i, x ∉ D i '' ball 0 (s i)) → f x = h x := fun x hx =>
      dif_neg fun ⟨q, hq⟩ => hx q.1 ⟨q.2, hq⟩
    refine ⟨f, fun i u hu => ?_, hf⟩
    by_cases hus : u ∈ ball 0 (s i)
    · have hx : ∃ q : Fin n × ℂ, q.2 ∈ ball 0 (s q.1) ∧ D q.1 q.2 = D i u := ⟨(i, u), hus, rfl⟩
      have h1 : f (D i u) = E hx.choose.1 hx.choose.2 := dif_pos hx
      obtain ⟨h2, h3⟩ := hx.choose_spec
      have h4 := hDsep _ _ _ ⟨_, hball _ h2, h3⟩ ⟨u, hu, rfl⟩
      rw [h1]
      generalize hx.choose = q at h2 h3 h4
      obtain ⟨j, v⟩ := q
      obtain rfl : j = i := h4
      rw [hDi j (hball j h2) hu h3]
    · have hx : ∀ j, D i u ∉ D j '' ball 0 (s j) := fun j ⟨v, hv, he⟩ => by
        obtain rfl := hDsep j i _ ⟨v, hball j hv, he⟩ ⟨u, hu, rfl⟩
        exact hus (hDi j (hball j hv) hu he ▸ hv)
      rw [mem_ball_zero_iff, not_lt] at hus
      exact (hf _ hx).trans (hDE i u hus (mem_ball_zero_iff.1 hu))
  -- where it is `h`
  set B : Set X := (U ∩ h ⁻¹' (⋃ i, E i '' closedBall 0 (s i))ᶜ) ∩
    (⋃ i, D i '' closedBall 0 (s i))ᶜ
  have hBo : IsOpen B := (hc.continuousOn.isOpen_inter_preimage hU
    (isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image_of_continuousOn
      ((hEc i).mono (hcball i))).isClosed).isOpen_compl).inter
    (isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image_of_continuousOn
      ((hDc i).mono (hcball i))).isClosed).isOpen_compl
  have hB : ∀ x ∈ B, h' x = h x := fun x hx => hout x fun i hi =>
    hx.2 (mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hi⟩)
  have hKB : ∀ x ∈ K, (∀ i, x ∉ D i '' closedBall 0 (s i)) → x ∈ B := fun x hx hxD =>
    ⟨⟨hKU hx, fun hE => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hE
      exact hxD i (hKE i x hx hi)⟩, fun hD' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hD'
      exact hxD i hi⟩
  set z₀ : (ι × Bool) ⊕ Fin 0 → OpenPartialHomeomorph X ℂ :=
    Sum.elim (fun k => z (.inl k)) Fin.elim0
  have hKcore : K ⊆ core z₀ r := by
    rintro x hx (k | i)
    exacts [hx (.inl k), i.elim0]
  have hKK₀ : ∀ σ, rim (z (.inl σ)) r ⊆ core z₀ r := fun σ => (hrimK _).trans hKcore
  have hD₀ : ∀ i, D i '' ball 0 (t i) ⊆ core z₀ r := by
    rintro i x hx (k | j)
    exacts [fun h => disjoint_left.1 (hDn i k) hx (image_mono ball_subset_closedBall h), j.elim0]
  have hK₀ : ∀ x ∈ core z₀ r, (x ∈ K ∧ x ∈ B) ∨ ∃ i, x ∈ D i '' closedBall 0 (s i) := by
    intro x hx
    by_cases hxD : ∃ i, x ∈ D i '' closedBall 0 (s i)
    · exact .inr hxD
    · rw [not_exists] at hxD
      have hxK : x ∈ K := by
        rintro (k | i) hσ
        · exact hx (.inl k) hσ
        · exact hxD i (image_mono ball_subset_closedBall
            (hDr i (image_mono ball_subset_closedBall hσ)))
      exact .inl ⟨hxK, hKB x hxK hxD⟩
  have hcase : ∀ x ∈ B ∪ ⋃ i, D i '' ball 0 (t i), x ∈ B ∨ ∃ i, x ∈ D i '' closedBall 0 (s i) := by
    rintro x (hx | hx)
    · exact .inl hx
    by_cases hxD : ∃ i, x ∈ D i '' closedBall 0 (s i)
    · exact .inr hxD
    rw [not_exists] at hxD
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact .inl (hKB x ((hDK i hi).resolve_right fun h => hxD i (image_mono ball_subset_closedBall
      (hDr i (image_mono ball_subset_closedBall h)))) hxD)
  have hBe : ∀ x ∈ B, h' =ᶠ[𝓝 x] h := fun x hx => by
    filter_upwards [hBo.mem_nhds hx] with y hy using hB y hy
  have hdisc : ∀ i, ∀ x ∈ D i '' ball 0 (t i),
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h' x ∧ HasDilatationLE h' {x} ε := by
    rintro i _ ⟨u, hu, rfl⟩
    refine contMDiffAt_hasDilatationLE_of_disc (hD i u hu) (hE i u hu)
      ((hEd i).mono (singleton_subset_iff.2 hu) le_rfl) ?_
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv using hin i v hv
  have hval : ∀ i, ∀ x ∈ D i '' closedBall 0 (s i), h' x ∈ E i '' closedBall 0 (s i) := by
    rintro i _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, (hin i u (hcball i hu)).symm⟩
  have hBE : ∀ x ∈ B, ∀ i, h' x ∉ E i '' closedBall 0 (s i) := fun x hx i hi =>
    hx.1.2 (mem_iUnion.2 ⟨i, hB x hx ▸ hi⟩)
  have hnE : ∀ k i, Disjoint (neck k) (E i '' closedBall 0 (s i)) := fun k i => by
    refine disjoint_left.2 fun y hy hyE => ?_
    obtain hyc | ⟨x, hx, rfl⟩ := hmem i y hyE
    exacts [disjoint_left.1 (hneckcap k i) hy hyc,
      hneckK k x hx.1 hy i (image_mono (hcball i) hx.2)]
  have hrim' : ∀ σ, h' '' rim (z (.inl σ)) r = h '' rim (z (.inl σ)) r := fun σ =>
    image_congr fun x hx => hout x fun i hi => disjoint_left.1 (hDn i σ) (image_mono (hball i) hi)
      (image_mono sphere_subset_closedBall hx)
  refine ⟨h', ⟨B ∪ ⋃ i, D i '' ball 0 (t i), neck, Fin.elim0,
    hBo.union (isOpen_iUnion fun i => hDo i _ Subset.rfl isOpen_ball), fun x hx => ?_,
    fun x hx => ?_, fun x hx y hy he => ?_, fun x hx => ?_, ?_, fun k => ⟨?_, ?_⟩,
    fun i => i.elim0, ?_, ?_⟩, hin, hout⟩
  · obtain h1 | ⟨i, hi⟩ := hK₀ x hx
    exacts [.inl h1.2, .inr (mem_iUnion.2 ⟨i, image_mono (hcball i) hi⟩)]
  · obtain hx | hx := hx
    · exact ((hc.contMDiffAt (hU.mem_nhds hx.1.1)).congr_of_eventuallyEq
        (hBe x hx)).contMDiffWithinAt
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (hdisc i x hi).1.contMDiffWithinAt
  · obtain hx | ⟨i, hi⟩ := hcase x hx <;> obtain hy | ⟨j, hj⟩ := hcase y hy
    · rw [hB x hx, hB y hy] at he
      exact hinj hx.1.1 hy.1.1 he
    · exact (hBE x hx j (he ▸ hval j y hj)).elim
    · exact (hBE y hy i (he ▸ hval i x hi)).elim
    · obtain rfl := hEE i j (h' x) (hval i x hi) (he ▸ hval j y hj)
      obtain ⟨u, hu, rfl⟩ := hi
      obtain ⟨v, hv, rfl⟩ := hj
      rw [hin i u (hcball i hu), hin i v (hcball i hv)] at he
      rw [hEi i (hcball i hu) (hcball i hv) he]
  · obtain h1 | ⟨i, hi⟩ := hK₀ x hx
    · intro L hL
      rw [(hBe x h1.2).mfderiv_eq] at hL
      exact hdil x h1.1 L hL
    · exact (hdisc i x (image_mono (hcball i) hi)).2 x rfl
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hb
    have hb' : h' x ∈ C.branchSet := hb.resolve_right fun ⟨i, _⟩ => i.elim0
    obtain h1 | ⟨i, hi⟩ := hK₀ x hx
    · exact disjoint_left.1 hfree ⟨x, h1.1, (hB x h1.2).symm⟩ (.inl hb')
    · obtain hc' | ⟨x', hx', he⟩ := hmem i _ (hval i x hi)
      · obtain ⟨-, -, -, -, -, hsp⟩ := (hcap i).1
        obtain ⟨q, hq⟩ := hb'
        exact C.mark_ne_branch i q ((hsp.subset ⟨hc', .inl ⟨q, hq⟩⟩).symm.trans hq.symm)
      · exact disjoint_left.1 hfree ⟨x', hx'.1, he⟩ (.inl hb')
  · have h1 := (hneck k).1.unmarked
    rw [← hrim', ← hrim'] at h1
    exact h1
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨hy, x, hx, rfl⟩
      obtain h1 | ⟨i, hi⟩ := hK₀ x hx
      · have h2 := (hneck k).2.subset ⟨hy, x, h1.1, (hB x h1.2).symm⟩
        rw [← hrim', ← hrim'] at h2
        exact h2
      · exact (disjoint_left.1 (hnE k i) hy (hval i x hi)).elim
    · refine ⟨?_, ?_⟩
      · change y ∈ h' '' rim (z (.inl (k, false))) r ∪ h' '' rim (z (.inl (k, true))) r at hy
        rw [hrim', hrim'] at hy
        exact ((hneck k).2.symm.subset hy).1
      · exact hy.elim (fun hy => image_mono (hKK₀ _) hy) fun hy => image_mono (hKK₀ _) hy
  · rintro (k | i) (k' | j) hne
    · exact hdisj fun he => hne (congrArg _ (Sum.inl_injective he))
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  · refine eq_univ_of_forall fun y => ?_
    have hcapE : ∀ i, y ∈ E i '' ball 0 (s i) → y ∈ h' '' core z₀ r := by
      rintro i ⟨u, hu, rfl⟩
      exact ⟨D i u, hD₀ i ⟨u, hball i hu, rfl⟩, hin i u (hball i hu)⟩
    obtain (⟨x, hx, rfl⟩ | hy) | hy := hcov.symm.subset (mem_univ y)
    · refine .inl (.inl ?_)
      by_cases hxD : ∃ i, x ∈ D i '' ball 0 (s i)
      · obtain ⟨i, hi⟩ := hxD
        refine hcapE i ?_
        rw [key i]
        rintro (⟨x', hx', he⟩ | hy | hy)
        · exact hx'.2 (hinj (hKU hx'.1) (hKU hx) he ▸ hi)
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
          exact hneckK k x hx hk i (image_mono (hball i) hi)
        · obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
          exact hj (hDsep j i x (image_mono (hball j) (hcapK j x hx hy)) (image_mono (hball i) hi))
      · rw [not_exists] at hxD
        exact ⟨x, hKcore hx, hout x hxD⟩
    · exact .inl (.inr hy)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      refine .inl (.inl (hcapE i ?_))
      rw [key i]
      rintro (⟨x, hx, rfl⟩ | hy | hy)
      · exact hx.2 (hcapK i x hx.1 hi)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
        exact disjoint_left.1 (hneckcap k i) hk hi
      · obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
        exact disjoint_left.1 (hcapcap j i hj) hy hi

omit [RiemannSurface X] [CompactSpace X] [Finite ι] in
/-- A larger bound keeps a curve nearly within by the same map. -/
theorem IsNearlyWithinBy.mono {ε' : ℝ} (hC : C.IsNearlyWithinBy z r ε h) (hε : ε ≤ ε') :
    C.IsNearlyWithinBy z r ε' h := by
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hrest⟩ := hC
  exact ⟨U, neck, cap, hU, hKU, hh, hinj, hdil.mono Subset.rfl hε, hrest⟩

end NodalCurve

end StableMappingClass.Moduli
