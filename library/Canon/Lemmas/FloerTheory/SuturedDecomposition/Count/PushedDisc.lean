/-
Holomorphic discs pushed along a biholomorphism of open pieces of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathHolomorphic
import Canon.Lemmas.FloerAnalysis.Stab.PushPath
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer

/-!
# Discs pushed along a biholomorphism of open pieces

A biholomorphism of an open piece of one surface onto an open piece of another acts on the tuples
of its points.  A holomorphic disc in such tuples between tori of curves goes to a holomorphic
disc between tori of curves that contain the images, with the same domain on the image of the
piece and with the domain zero outside it.

## Main results

* `FarFloer.Sutured.domain_mapPoints`: the domain of the image of a disc.
* `FarFloer.Sutured.exists_pushed_disc`: the image is a holomorphic disc with that domain.
-/

open Set Filter Metric Topology TopologicalSpace SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

open HeegaardFloer FloerAnalysis

variable {S' S : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {e : OpenPartialHomeomorph S' S} {a' b' : Fin d → Set S'} {a b : Fin d → Set S}
  {x' y' : SymmetricProductSpace S' d} {x y : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d)}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

omit [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] in
/-- A point of the piece over a point off the curves is off the curves. -/
theorem mem_offCurves_of_apply (ha : ∀ k, ∀ p ∈ a' k, p ∈ e.source → e p ∈ a k)
    (hb : ∀ k, ∀ p ∈ b' k, p ∈ e.source → e p ∈ b k) {p : S'} (hp : p ∈ e.source)
    (h : e p ∈ offCurves a b) : p ∈ offCurves a' b' := by
  obtain ⟨h₁, h₂⟩ := notMem_of_mem_offCurves h
  rintro (h' | h') <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h'
  exacts [h₁ k (ha k p hk hp), h₂ k (hb k p hk hp)]

/-- **The domain of the image of a disc** is that of the disc carried by the biholomorphism, and
zero outside the image of the piece. -/
theorem domain_mapPoints (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (ha : ∀ k, ∀ p ∈ a' k, p ∈ e.source → e p ∈ a k)
    (hb : ∀ k, ∀ p ∈ b' k, p ∈ e.source → e p ∈ b k)
    (hu : IsWhitneyDisk (torus a') (torus b') x' y' u)
    (hus : ∀ z, ∀ p ∈ points (u z), p ∈ e.source) (huv : ∀ z, points (v z) = (points (u z)).map e)
    (hv : IsWhitneyDisk (torus a) (torus b) x y v) {f : S' → ℤ}
    (hf : IsDomain a' b' (Quot.mk _ ⟨u, hu⟩) f) {g : S → ℤ}
    (hg : IsDomain a b (Quot.mk _ ⟨v, hv⟩) g) :
    EqOn g (e.target.indicator (f ∘ e.symm)) (offCurves a b) := by
  classical
  intro q hq
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hq
  by_cases hqt : q ∈ e.target
  swap
  · rw [indicator_of_notMem hqt]
    refine ((hg q hq 0).1 (Stab.hasClassMultiplicity_zero_of_notMem_points hv fun z hz => ?_)).symm
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 (huv z ▸ hz)
    exact hqt (e.map_source (hus z p hp))
  rw [indicator_of_mem hqt, Function.comp_apply]
  set p := e.symm q
  have hp : p ∈ e.source := e.map_target hqt
  have hpq : e p = q := e.right_inv hqt
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves (mem_offCurves_of_apply ha hb hp (hpq.symm ▸ hq))
  -- the disc in the piece
  set T : Opens S' := ⟨e.source, e.open_source⟩
  have hT : Nonempty T := ⟨⟨p, hp⟩⟩
  set v₀ := T.openPartialHomeomorphSubtypeCoe hT
  have hv₀ : v₀.target = e.source := by simp [v₀, T]
  set F₀ := Stab.mapPoints d v₀
  have hsrc : ∀ z, u z ∈ F₀.target := fun z c hc => hv₀.symm ▸ hus z c hc
  let u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace T d) :=
    ⟨fun z => F₀.symm (u z), F₀.continuousOn_symm.comp_continuous u.continuous hsrc⟩
  let F₁ : C(SymmetricProductSpace T d, SymmetricProductSpace S' d) :=
    ⟨SymmetricProductSpace.map Subtype.val,
      (continuousOn_map isOpen_univ continuous_subtype_val.continuousOn).comp_continuous
        continuous_id fun _ _ _ => mem_univ _⟩
  have hmc : Continuous (e ∘ (Subtype.val : T → S')) :=
    e.continuousOn.comp_continuous continuous_subtype_val fun c => c.2
  let F₂ : C(SymmetricProductSpace T d, SymmetricProductSpace S d) :=
    ⟨SymmetricProductSpace.map (e ∘ Subtype.val),
      (continuousOn_map isOpen_univ hmc.continuousOn).comp_continuous
        continuous_id fun _ _ _ => mem_univ _⟩
  have h₁ : F₁.comp u₀ = u := ContinuousMap.ext fun z => F₀.right_inv (hsrc z)
  have h₂ : F₂.comp u₀ = v := ContinuousMap.ext fun z => SymmetricProductSpace.ext (by
    rw [huv z, ← h₁]
    simp [F₂, F₁, u₀, points_map, Multiset.map_map])
  have hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (⟨p, hp⟩ : T) ∉ points (u₀ z) := fun z hz hm => by
    have hmem : p ∈ points (u z) := by
      rw [← h₁]
      exact Multiset.mem_map_of_mem Subtype.val hm
    rcases le_total 0 (z : ℂ).re with hre | hre
    · obtain ⟨P, hP, hPz⟩ := hu.2.2.1 z hz hre
      obtain ⟨k, hk⟩ := mem_points_mk.1 (hPz.symm ▸ hmem)
      exact hpa k (hk ▸ hP k)
    · obtain ⟨P, hP, hPz⟩ := hu.2.2.2 z hz hre
      obtain ⟨k, hk⟩ := mem_points_mk.1 (hPz.symm ▸ hmem)
      exact hpb k (hk ▸ hP k)
  obtain ⟨n, hn⟩ := exists_hasWindingAt (w := (⟨p, hp⟩ : T)) (u := u₀) fun z hz P hP k hk => by
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    refine hbd ⟨z, hz'⟩ hz ?_
    rw [diskExtension, dif_pos hz'] at hP
    rw [← hP]
    exact mem_points_mk.2 ⟨k, hk⟩
  have hchart : ∀ c : T, chartAt ℂ (⟨p, hp⟩ : T) c = chartAt ℂ p c.1 := fun c => rfl
  have hn₁ := Stab.hasWindingAt_comp (f := (Subtype.val : T → S')) (F := F₁) (R := 0)
    (q := ⟨p, hp⟩) (q' := p) (fun s => by rw [zero_add]; exact points_map _ s)
    (Multiset.notMem_zero _) (fun c => ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩)
    continuous_subtype_val.continuousAt (Eventually.of_forall fun c => (hchart c).symm) hbd hn
  rw [h₁] at hn₁
  have hfp := hn₁.unique (hasWindingAt_of_isDomain hu hf hpa hpb)
  set φ : ℂ → ℂ := chartAt ℂ q ∘ e ∘ (chartAt ℂ p).symm
  have hps : p ∈ (e ≫ₕ chartAt ℂ q).source :=
    ⟨hp, show e p ∈ (chartAt ℂ q).source by rw [hpq]; exact mem_chart_source ℂ q⟩
  have hat : e ≫ₕ chartAt ℂ q ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S' :=
    Stab.trans_chart_mem_maximalAtlas he hes (IsManifold.chart_mem_maximalAtlas _)
  have hd := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas p) hat
    (mem_chart_source ℂ p) hps).hasDerivAt
  have hd0 := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p) hat
    (mem_chart_source ℂ p) hps
  have hn₂ := Stab.hasWindingAt_comp_of_hasFDerivAt (f := e ∘ (Subtype.val : T → S'))
    (F := F₂) (R := 0) (q := ⟨p, hp⟩) (q' := q)
    (fun s => by rw [zero_add]; exact points_map _ s) (Multiset.notMem_zero _)
    (fun c => ⟨fun h => Subtype.ext (e.injOn c.2 hp (h.trans hpq.symm)),
      fun h => h ▸ hpq⟩) hmc.continuousAt (φ := φ)
    (hd.hasFDerivAt.restrictScalars ℝ) ?_ ?_ hbd hn
  · rw [h₂, hfp] at hn₂
    exact (hasWindingAt_of_isDomain hv hg hqa hqb).unique hn₂
  · exact det_restrictScalars_pos _ (by simpa using hd0)
  · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with c hc
    simp [φ, hchart, (chartAt ℂ p).left_inv hc]

/-- **Pushed discs.**  A holomorphic disc with all points in the piece goes to a holomorphic disc
with the domain carried by the biholomorphism. -/
theorem exists_pushed_disc (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (ha : ∀ k, ∀ p ∈ a' k, p ∈ e.source → e p ∈ a k)
    (hb : ∀ k, ∀ p ∈ b' k, p ∈ e.source → e p ∈ b k)
    (hx : points x = (points x').map e) (hy : points y = (points y').map e)
    {φ' : WhitneyClass (torus a') (torus b') x' y'}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) _) (torus a') (torus b')
      x' y' φ')
    (hus : ∀ z, ∀ p ∈ points (u z), p ∈ e.source) {F' : S' → ℤ} (hF' : IsDomain a' b' φ' F') :
    ∃ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (φ : WhitneyClass (torus a) (torus b) x y),
      v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) _) (torus a) (torus b) x y φ ∧
      (∀ z, points (v z) = (points (u z)).map e) ∧
      ∀ F, IsDomain a b φ F →
        EqOn F (e.target.indicator (F' ∘ e.symm)) (offCurves a b) := by
  obtain ⟨-, hW, rfl, hol⟩ := hu
  have hsrc : ∀ z, u z ∈ (Stab.mapPoints d e).source := hus
  let v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun z => Stab.mapPoints d e (u z),
      (Stab.mapPoints d e).continuousOn.comp_continuous u.continuous hsrc⟩
  have hpts : ∀ z, points (v z) = (points (u z)).map e := fun z => points_map e (u z)
  have htorus : ∀ {c' : Fin d → Set S'} {c : Fin d → Set S},
      (∀ k, ∀ p ∈ c' k, p ∈ e.source → e p ∈ c k) → ∀ z, u z ∈ torus c' → v z ∈ torus c := by
    intro c' c hc z hz
    obtain ⟨P, hP, hPz⟩ := hz
    refine ⟨e ∘ P, fun k => hc k (P k) (hP k) (hus z _ (hPz ▸ mem_points_mk.2 ⟨k, rfl⟩)), ?_⟩
    exact (map_mk e P).symm.trans (congrArg (SymmetricProductSpace.map e) hPz)
  have hV : IsWhitneyDisk (torus a) (torus b) x y v :=
    ⟨fun z hz => SymmetricProductSpace.ext (by rw [hpts, hW.1 z hz, hx]),
      fun z hz => SymmetricProductSpace.ext (by rw [hpts, hW.2.1 z hz, hy]),
      fun z hz hre => htorus ha z (hW.2.2.1 z hz hre),
      fun z hz hre => htorus hb z (hW.2.2.2 z hz hre)⟩
  refine ⟨v, _, ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hV, rfl,
    Stab.isHolomorphicDisk_of_intertwinesOn (Stab.contMDiffOn_mapPoints_real he hes)
      (fun s p hp w => ?_) hsrc (fun z => rfl) hol⟩, hpts,
    fun F hF => domain_mapPoints he hes ha hb hW hus hpts hV hF' hF⟩
  exact Stab.mfderiv_smul_I_of_mdifferentiableAt
    (((Stab.contMDiffOn_mapPoints he hes).contMDiffAt
      ((Stab.mapPoints d e).open_source.mem_nhds hp)).mdifferentiableAt (by simp)) w

end FarFloer.Sutured

end
