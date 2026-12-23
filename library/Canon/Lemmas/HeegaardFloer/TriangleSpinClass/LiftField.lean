/-
Fields of a moving tuple from the lifts of a normal.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.SpinClass.SideTurns
import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceField
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.PushedTurns
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TupleDiscs
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TupleTurns

/-!
# Fields of a moving tuple from the lifts of a normal

Over a surface that is the level of a gradient-like field `w` of a handlebody, let spinors of `w` be
given off the trajectories of the points of a moving tuple.  The tangent vectors with the normal
coordinate `1` against them make fields of the tuple.

## Main results

* `FloerAnalysis.TriangleSpinClass.exists_isTupleField_of_lift`: the fields.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily PoleDegree EulerVect
open FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.SpinClass
open FloerAnalysis.SpinPairing

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {g : ℕ}

omit [T2Space M] [CompactSpace M] in
/-- Along a loop in the surface a field turns against the one with the normal coordinate `1` as
often as its normal coordinate. -/
theorem winds_div_of_normal_field (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target, 0 < surfaceTriple ι L w (chartAt ℂ p₀) u)
    {V : S → ℂ} (hV : IsContinuousField V) {η : ℝ → S} (hη : Continuous η)
    (hηp : Periodic η (2 * π)) {s : M → ℂ × ℂ} (hs : Continuous fun θ => s (ι (η θ)))
    (hsp : ∀ θ, IsSpinor (L (ι (η θ)) (w (ι (η θ)))) (s (ι (η θ))) ∧ s (ι (η θ)) ≠ 0) {Y : S → ℂ}
    (hY : ∀ θ, normal (s (ι (η θ))) (surfaceVel ι L (η θ) (Y (η θ))) = 1) {n : ℤ}
    (hn : Winds (fun θ => normal (s (ι (η θ))) (surfaceVel ι L (η θ) (V (η θ)))) n) :
    Winds (fun θ => V (η θ) / Y (η θ)) n := by
  have h := winds_div_of_normal hι hdι hLc hLi (τ := 1) (.inl rfl)
    (fun p₀ u hu => by simpa using hsign p₀ u hu) hη hηp hs (fun θ => by simp only [hηp θ]) hsp
    (U := fun θ => V (η θ)) (continuousOn_univ.1 (continuousOn_surfaceVel hι hLc hη.continuousOn
      fun p₀ => (hV _ (IsManifold.chart_mem_maximalAtlas p₀)).comp hη.continuousOn
        fun θ hθ => hθ.2))
    (fun θ => by simp only [hηp θ]) (fun _ => rfl) hY hn
  rwa [one_mul] at h

/-- **The fields of a moving tuple.**  There is a closed set `K` of points of the handlebody and
times, off the trajectories of the tuple and of `z` and, for the times `t > 0`, in the surface, such
that every lift of `w` over `K` to spinors gives fields of the tuple.  On a given closed set `E` off
the tuple the fields have the normal coordinate `1`. -/
theorem exists_isTupleField_of_lift (F : LowerFlow w g) (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hemb : Topology.IsEmbedding ι) (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p))
    (hrange : range ι = F.level) (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q))
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target, 0 < surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a : Fin g → Circle → S} (ha : IsCurveFamily a) (hsm : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hFc : ∀ i, range (fun s => ι (a i s)) = F.circle i) {V : S → ℂ} (hV : IsContinuousField V)
    (hPa : PointsTo a (fun _ => 1) V) {Φ : ℝ → S → S} (hΦ : IsPush Φ V) {z : S}
    (hz : ∀ i, z ∉ range (a i)) {v : Fin g → ℝ → ℝ} (hv : ∀ k, ContinuousOn (v k) (Icc 0 1))
    {E : Set (S × unitInterval)} (hE : IsClosed E)
    (hEv : ∀ x ∈ E, x.1 ∉ insert z (range fun k => a k (Circle.exp (v k x.2)))) :
    ∃ K : Set (M × unitInterval), IsClosed K ∧ (∀ x ∈ E, (ι x.1, x.2) ∈ K) ∧
      (∀ x ∈ K, x.1 ∈ F.below ∧ (x.2 = 0 ∨ x.1 ∈ range ι)) ∧
      (∀ x ∈ K, ∀ p ∈ insert z (range fun k => a k (Circle.exp (v k x.2))),
        x.1 ∉ trajectory w (ι p)) ∧
      ∀ s : M × unitInterval → ℂ × ℂ, ContinuousOn s K →
        (∀ x ∈ K, IsSpinor (L x.1 (w x.1)) (s x) ∧ s x ≠ 0) →
        ∃ Y : ℝ → S → ℂ, IsTupleField V Φ a z (fun t k => a k (Circle.exp (v k t))) Y ∧
          ∀ x ∈ E, normal (s (ι x.1, x.2)) (surfaceVel ι L x.1 (Y x.2 x.1)) = 1 := by
  have : CompactSpace S :=
    (⟨hemb, hrange ▸ F.isClosed_level⟩ : Topology.IsClosedEmbedding ι).compactSpace
  -- a small push
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ d : ℤ, d = 1 ∨ d = -1 → ∃ K ⊆ F.below, IsClosed K ∧
      (∀ i s, ι (Φ (d * r) (a i s)) ∈ K) ∧
      (∀ p ∈ insert z (⋃ i, range (a i)), Disjoint K (trajectory w (ι p))) ∧
      ∀ s : M → ℂ × ℂ, ContinuousOn s K → (∀ q ∈ K, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) →
        ∀ i, Winds (fun θ => normal (s (ι (Φ (d * r) (a i (Circle.exp θ)))))
          (surfaceVel ι L (Φ (d * r) (a i (Circle.exp θ)))
            (V (Φ (d * r) (a i (Circle.exp θ)))))) (-d) := by
    filter_upwards [eventually_winds_pushed F hι hemb hdι hrange hLc hLi hsign ha hsm hFc hV hPa
        hΦ hz (d := 1) (.inl rfl), eventually_winds_pushed F hι hemb hdι hrange hLc hLi hsign ha hsm
        hFc hV hPa hΦ hz (d := -1) (.inr rfl)] with r h1 h2 d hd
    rcases hd with rfl | rfl
    exacts [h1, h2]
  obtain ⟨r₀, hK, hr, hr₀⟩ := (hev.and ((eventually_forall_push ha hV hPa hΦ hz).and
    self_mem_nhdsWithin)).exists
  replace hr₀ : 0 < r₀ := hr₀
  choose! K hKb hKc hKι hKt hKw using hK
  have habs : ∀ d : ℤ, d = 1 ∨ d = -1 → |d * r₀| ≤ r₀ ∧ d * r₀ ≠ 0 := by
    rintro d (rfl | rfl) <;> simp [abs_of_pos hr₀, hr₀.ne']
  have hcirc : ∀ d i, Continuous fun s : Circle => Φ (d * r₀) (a i s) := fun d i =>
    hΦ.continuous.comp (continuous_const.prodMk (ha.continuous i))
  -- the surface part
  let B : ℤ → Set (S × unitInterval) := fun d => ⋃ i, range fun s => (Φ (d * r₀) (a i s), 0)
  have hB : ∀ d, IsClosed (B d) := fun d => isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hcirc d i).prodMk continuous_const)).isClosed
  have hBv : ∀ d : ℤ, d = 1 ∨ d = -1 → ∀ x ∈ B d,
      x.1 ∉ insert z (range fun k => a k (Circle.exp (v k x.2))) := fun d hd x hx => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    rintro (e | ⟨k, e⟩)
    · exact (hr _ (habs d hd).1 i s).1 e
    · exact (hr _ (habs d hd).1 i s).2.2 (habs d hd).2 k _ e.symm
  obtain ⟨O, hO, hEO, hOv, hext⟩ := exists_isClosed_extension (γ := fun i θ => a i (Circle.exp θ))
    (fun i => (hsm i).comp contMDiff_circleExp) (fun i θ => by simp only [Circle.periodic_exp θ])
    (fun i θ => by
      rw [RegionIndex.curveVelocity_comp_exp (ha.contMDiff i)]
      exact ha.velocity_ne_zero i _)
    (fun i s t e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ha.injective i e)
      exact ⟨m, by linarith⟩)
    (fun i j hij => (ha.disjoint hij).mono (range_comp_subset_range Circle.exp (a i))
      (range_comp_subset_range Circle.exp (a j)))
    hV (fun i θ => hPa.ne_zero i _) (fun i h => hz i (range_comp_subset_range Circle.exp (a i) h))
    (v := fun k (t : unitInterval) => v k t) (fun k => (hv k).comp_continuous continuous_subtype_val
      fun t => t.2) (hE.union ((hB 1).union (hB (-1)))) (by
        rintro x (hx | hx | hx)
        exacts [hEv x hx, hBv 1 (.inl rfl) x hx, hBv (-1) (.inr rfl) x hx])
  have hlev : ∀ p, ι p ∈ F.level := fun p => hrange.le (mem_range_self p)
  have hιO : Continuous fun x : S × unitInterval => (ι x.1, x.2) :=
    (hemb.continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨(fun x : S × unitInterval => (ι x.1, x.2)) '' O ∪ (K 1 ∪ K (-1)) ×ˢ {0},
    (hO.isCompact.image hιO).isClosed.union
      (((hKc 1 (.inl rfl)).union (hKc (-1) (.inr rfl))).prod isClosed_singleton),
    fun x hx => .inl ⟨x, hEO (.inl hx), rfl⟩, ?_, ?_, fun s hs hsp => ?_⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨hx | hx, h0⟩)
    · exact ⟨F.mem_below_of_level (hlev _), .inr (mem_range_self _)⟩
    · exact ⟨hKb 1 (.inl rfl) hx, .inl h0⟩
    · exact ⟨hKb (-1) (.inr rfl) hx, .inl h0⟩
  · have hsub : ∀ t : unitInterval, insert z (range fun k => a k (Circle.exp (v k t))) ⊆
        insert z (⋃ i, range (a i)) := fun t => insert_subset_insert
      (range_subset_iff.2 fun k => mem_iUnion.2 ⟨k, mem_range_self _⟩)
    rintro _ (⟨x, hx, rfl⟩ | ⟨hx | hx, h0⟩) p hp
    · rintro ⟨γ, hγ, hγ0, hγx⟩
      refine disjoint_left.1 (F.disjoint_trajectory (K := {ι x.1}) hγ (hγ0 ▸ hlev p) ?_) rfl hγx
      rintro _ rfl
      refine ⟨F.ne_zero_of_level (hlev _), fun _ e => hOv x hx ?_⟩
      rw [F.exit_level (hlev _), hγ0] at e
      exact hemb.injective e ▸ hp
    · exact disjoint_left.1 (hKt 1 (.inl rfl) p (hsub _ hp)) hx
    · exact disjoint_left.1 (hKt (-1) (.inr rfl) p (hsub _ hp)) hx
  -- the fields
  have hsign' : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < ((1 : ℤ) : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u := fun p₀ u hu => by
    simpa using hsign p₀ u hu
  have hsO : ∀ x ∈ O, IsSpinor (L (ι x.1) (w (ι x.1))) (s (ι x.1, x.2)) ∧ s (ι x.1, x.2) ≠ 0 :=
    fun x hx => hsp _ (.inl ⟨x, hx, rfl⟩)
  have hex : ∀ x ∈ O, ∃ y, normal (s (ι x.1, x.2)) (surfaceVel ι L x.1 y) = 1 := fun x hx =>
    exists_normal_eq_one hι hsign' (hsO x hx)
  choose! Y₀ hY₀ using hex
  obtain ⟨Y, hY, hY0, hYO⟩ := hext Y₀
    (fun φ hφ => continuousOn_component_of_normal (P := Prod.fst) hι hLc hsign' continuousOn_fst
      (s := fun x => s (ι x.1, x.2))
      (hs.comp hιO.continuousOn fun x hx => .inl ⟨x, hx.1, rfl⟩) (fun x hx => hsO x hx.1)
      continuousOn_const (fun x hx => hY₀ x hx.1) hφ fun x hx => hx.2)
    fun x hx e => by
      have h := hY₀ x hx
      have e0 : surfaceVel ι L x.1 0 = 0 := by
        simpa using surfaceVel_smul (ι := ι) (L := L) x.1 0 0
      simp [e, e0, normal_eq] at h
  refine ⟨fun t p => Y (p, projIcc 0 1 zero_le_one t),
    isTupleField_of_turns ha hV hPa hΦ hr₀ hr hY hY0 fun i d hd => ?_, fun x hx => ?_⟩
  · set η : ℝ → S := fun θ => Φ (d * r₀) (a i (Circle.exp θ))
    have hη : Continuous η := (hcirc d i).comp Circle.exp.continuous
    have hηp : Periodic η (2 * π) := fun θ => by simp only [η, Circle.periodic_exp θ]
    have hηO : ∀ θ, (η θ, (0 : unitInterval)) ∈ O := fun θ => hEO <| by
      have h : (η θ, (0 : unitInterval)) ∈ B d := mem_iUnion.2 ⟨i, _, rfl⟩
      rcases hd with rfl | rfl
      exacts [.inr (.inl h), .inr (.inr h)]
    have hKs : K d ×ˢ {(0 : unitInterval)} ⊆ (fun x : S × unitInterval => (ι x.1, x.2)) '' O ∪
        (K 1 ∪ K (-1)) ×ˢ {0} := fun x hx => .inr ⟨by
      rcases hd with rfl | rfl
      exacts [.inl hx.1, .inr hx.1], hx.2⟩
    have hw := hKw d hd (fun q => s (q, 0)) (hs.comp (by fun_prop) fun q hq =>
      hKs (mk_mem_prod hq rfl)) (fun q hq => hsp _ (hKs (mk_mem_prod hq rfl))) i
    exact winds_div_of_normal_field hι hdι hLc hLi hsign hV hη hηp (s := fun q => s (q, 0))
      (hs.comp_continuous ((hemb.continuous.comp hη).prodMk continuous_const)
        fun θ => .inl ⟨(η θ, 0), hηO θ, rfl⟩) (fun θ => hsO (η θ, 0) (hηO θ))
      (Y := fun p => Y (p, 0)) (fun θ => by rw [hYO (hηO θ)]; exact hY₀ (η θ, 0) (hηO θ)) hw
  · have hxO := hEO (.inl hx)
    simp only [projIcc_val]
    rw [hYO hxO]
    exact hY₀ x hxO

end FloerAnalysis.TriangleSpinClass

end
