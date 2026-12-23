/-
Necks around surfaces are cut and joined crosswise.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckConnected

/-!
# Necks are joined crosswise

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsCut.exists_isExchange`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck

variable {K : SurfaceNeck} {ν : Type} {X W : Piece (Fin 2 → ℤˣ) pairTwist}
  {a b : ν → K.piece → X} {V : Opens X}

variable (K) in
/-- The middles of necks are compact. -/
theorem isCompact_middle : IsCompact {x : K.piece | ‖K.plane x‖ = 1} := by
  have h1 : IsCompact (Metric.sphere (0 : ℂ) 1 ×ˢ (univ : Set K)) :=
    (isCompact_sphere 0 1).prod isCompact_univ
  have h2 : K.base ⁻¹' (Metric.sphere (0 : ℂ) 1 ×ˢ univ) = {x | ‖K.plane x‖ = 1} := by
    ext x
    simp [plane]
  rw [← h2]
  refine isCompact_preimage_base h1 fun p hp => ?_
  have h3 : ‖p.1‖ = 1 := by simpa using hp.1
  constructor <;> rw [h3, ← Real.exp_zero] <;> exact Real.exp_lt_exp.2 (by norm_num)

namespace IsCut

variable (h : K.IsCut a b V) {U : Opens W} {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U}
  {m : W.restrict U hU → X} {c : ν → K.piece → W} (hc : ∀ i, Piece.IsPart (c i))
  (hcU : ∀ i x, c i x ∈ U ↔ ‖K.plane x‖ ≠ 1) (hUc : ∀ y ∉ U, ∃ i x, ‖K.plane x‖ = 1 ∧ c i x = y)
  (hm : ∀ i x (h : c i x ∈ U), (‖K.plane x‖ < 1 → m ⟨c i x, h⟩ = a i x) ∧
    (1 < ‖K.plane x‖ → m ⟨c i x, h⟩ = b i x))

include h hc hcU hUc hm

/-- The map to `V` goes to the middles of the necks there. -/
theorem eventually_mem {O : Set X} (hO : IsOpen O)
    (hZ : ∀ i x, ‖K.plane x‖ = 1 → a i x ∈ O ∧ b i x ∈ O) :
    ∀ᶠ x in 𝓝ˢ (U : Set W)ᶜ, ∀ h : x ∈ U, m ⟨x, h⟩ ∈ O := by
  rw [eventually_nhdsSet_iff_forall]
  intro y hy
  obtain ⟨i, x, hx, rfl⟩ := hUc y hy
  have h1 : ∀ᶠ z in 𝓝 x, a i z ∈ O ∧ b i z ∈ O :=
    ((h.isPart_left i).contMDiff.continuous.continuousAt.eventually_mem
      (hO.mem_nhds (hZ i x hx).1)).and
      ((h.isPart_right i).contMDiff.continuous.continuousAt.eventually_mem
        (hO.mem_nhds (hZ i x hx).2))
  filter_upwards [(hc i).isOpenEmbedding.isOpenMap.image_mem_nhds h1]
  rintro _ ⟨z, hz, rfl⟩ hzU
  rcases lt_or_gt_of_ne ((hcU i z).1 hzU) with h2 | h2
  · rw [(hm i z hzU).1 h2]
    exact hz.1
  · rw [(hm i z hzU).2 h2]
    exact hz.2

omit hUc in
/-- The rest of `V` is closed. -/
theorem isClosed_rest (hmo : IsOpenMap m) {O : Set W} (hO : IsOpen O) (hUO : (U : Set W)ᶜ ⊆ O) :
    IsClosed {y | y ∈ V ∧ ∀ (x : W) (h : x ∈ U), x ∈ O → m ⟨x, h⟩ ≠ y} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have h1 : ∀ i x, ‖K.plane x‖ = 1 → ∀ᶠ z in 𝓝 x, c i z ∈ O := fun i x hx =>
    (hc i).contMDiff.continuous.continuousAt.eventually_mem (hO.mem_nhds (hUO fun h =>
      (hcU i x).1 h hx))
  have h2 : ∀ i z, c i z ∈ O → ‖K.plane z‖ < 1 →
      ∃ (w : W) (hw : w ∈ U), w ∈ O ∧ m ⟨w, hw⟩ = a i z := fun i z hz hz' =>
    ⟨_, (hcU i z).2 hz'.ne, hz, (hm i z _).1 hz'⟩
  have h3 : ∀ i z, c i z ∈ O → 1 < ‖K.plane z‖ →
      ∃ (w : W) (hw : w ∈ U), w ∈ O ∧ m ⟨w, hw⟩ = b i z := fun i z hz hz' =>
    ⟨_, (hcU i z).2 hz'.ne', hz, (hm i z _).2 hz'⟩
  rcases h.mem_or (closure_mono (fun _ h => h.1) hy) with h4 | ⟨i, x, hx, hxy⟩
  · refine ⟨h4, fun x hxU hxO hxy => ?_⟩
    have h5 : m '' {z | Subtype.val (p := (· ∈ U)) z ∈ O} ∈ 𝓝 y := hxy ▸
      hmo.image_mem_nhds ((hO.preimage continuous_subtype_val).mem_nhds hxO)
    obtain ⟨_, ⟨z, hz, rfl⟩, -, hz'⟩ := mem_closure_iff_nhds.1 hy _ h5
    exact hz' z.1 z.2 hz rfl
  have h5 : ∀ᶠ z in 𝓝 y, z ∈ V → ∃ (w : W) (hw : w ∈ U), w ∈ O ∧ m ⟨w, hw⟩ = z := by
    rcases hxy with rfl | rfl
    · refine mem_of_superset ((h.isPart_left i).isOpenEmbedding.isOpenMap.image_mem_nhds
        (?_ : ∀ᶠ z in 𝓝 x, a i z ∈ V → ∃ (w : W) (hw : w ∈ U), w ∈ O ∧ m ⟨w, hw⟩ = a i z)) (by
          rintro _ ⟨z, hz, rfl⟩
          exact hz)
      rcases h.left_or i with ⟨j, hj⟩ | hi
      · filter_upwards [h1 i x hx, h1 j x hx] with z hz hz' hzV
        rcases lt_trichotomy ‖K.plane z‖ 1 with h6 | h6 | h6
        exacts [h2 i z hz h6, absurd hzV (h.notMem i h6).1, hj ▸ h3 j z hz' h6]
      · filter_upwards [h1 i x hx] with z hz hzV
        rcases lt_trichotomy ‖K.plane z‖ 1 with h6 | h6 | h6
        exacts [h2 i z hz h6, absurd hzV (h.notMem i h6).1, absurd hzV (hi z h6)]
    · refine mem_of_superset ((h.isPart_right i).isOpenEmbedding.isOpenMap.image_mem_nhds
        (?_ : ∀ᶠ z in 𝓝 x, b i z ∈ V → ∃ (w : W) (hw : w ∈ U), w ∈ O ∧ m ⟨w, hw⟩ = b i z)) (by
          rintro _ ⟨z, hz, rfl⟩
          exact hz)
      rcases h.right_or i with ⟨j, hj⟩ | hi
      · filter_upwards [h1 i x hx, h1 j x hx] with z hz hz' hzV
        rcases lt_trichotomy ‖K.plane z‖ 1 with h6 | h6 | h6
        exacts [hj ▸ h2 j z hz' h6, absurd hzV (h.notMem i h6).2, h3 i z hz h6]
      · filter_upwards [h1 i x hx] with z hz hzV
        rcases lt_trichotomy ‖K.plane z‖ 1 with h6 | h6 | h6
        exacts [absurd hzV (hi z h6), absurd hzV (h.notMem i h6).2, h3 i z hz h6]
  obtain ⟨z, hz, hzV, hz'⟩ := mem_closure_iff_nhds.1 hy _ h5
  obtain ⟨w, hw, hwO, hwz⟩ := hz hzV
  exact absurd hwz (hz' w hw hwO)

end IsCut

/-- **Necks are cut and joined crosswise** by means of a piece `W` which contains the new necks. -/
theorem IsCut.exists_isExchange [Finite ν] {X : TwistedSpace} {a b : ν → K.piece → X.toPiece}
    {V : Opens X.toPiece} (h : K.IsCut a b V) {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V}
    (hE : Piece.HasEnds (V := X.toPiece.restrict V hV) fun x : V => X.time x.1)
    {U : Opens W} {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U} {m : W.restrict U hU → X.toPiece}
    {c : ν → K.piece → W} (hc : ∀ i, Piece.IsPart (c i)) (hcU : ∀ i x, c i x ∈ U ↔ ‖K.plane x‖ ≠ 1)
    (hUc : ∀ y ∉ U, ∃ i x, ‖K.plane x‖ = 1 ∧ c i x = y)
    (hcd : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j))) {w : W → ℍ[ℝ]}
    (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ w) (hw1 : ∀ x, w x * w x = -1)
    (hwG : ∀ (g : Fin 2 → ℤˣ) x, w (g • x) = w x)
    (hcw : ∀ i, Piece.CarriesField (c i) (fun x => normalField K.normal (K.base x).2) w)
    (hm : Piece.IsPart m) (hmV : ∀ x, m x ∈ V)
    (hmw : Piece.CarriesField m (fun x : U => w x) X.complexField)
    (hmc : ∀ i x (h : c i x ∈ U), (‖K.plane x‖ < 1 → m ⟨c i x, h⟩ = a i x) ∧
      (1 < ‖K.plane x‖ → m ⟨c i x, h⟩ = b i x)) :
    ∃ (Y : TwistedSpace) (ι : X.toPiece.restrict V hV → Y.toPiece) (s : W → Y.toPiece),
      K.IsExchange a b (fun i => s ∘ c i) ι ∧ Piece.IsPart s ∧
      Piece.CarriesField s w Y.complexField ∧ (∀ x : U, ι ⟨m x, hmV x⟩ = s x) ∧
      ∀ (x : V) (y : W), ι x = s y → ∃ hy : y ∈ U, m ⟨y, hy⟩ = x := by
  let τ : X.toPiece → ℝ := X.time
  have hτ : Continuous τ := X.isEndSystem.contMDiff.continuous
  let Z : Set X.toPiece := ⋃ i, a i '' {x | ‖K.plane x‖ = 1} ∪ b i '' {x | ‖K.plane x‖ = 1}
  have hZ : IsCompact Z := isCompact_iUnion fun i =>
    (K.isCompact_middle.image (h.isPart_left i).contMDiff.continuous).union
      (K.isCompact_middle.image (h.isPart_right i).contMDiff.continuous)
  obtain ⟨C, hC⟩ := (hZ.image hτ).bddAbove
  obtain ⟨c₀, hc₀, hc₀'⟩ : ∃ c₀, 0 ≤ c₀ ∧ ∀ z ∈ Z, τ z < c₀ :=
    ⟨|C| + 1, by positivity, fun z hz => ((hC (mem_image_of_mem τ hz)).trans
      (le_abs_self C)).trans_lt (lt_add_one _)⟩
  have hZ' : ∀ i x, ‖K.plane x‖ = 1 → a i x ∈ Z ∧ b i x ∈ Z := fun i x hx =>
    ⟨mem_iUnion_of_mem i (.inl ⟨x, hx, rfl⟩), mem_iUnion_of_mem i (.inr ⟨x, hx, rfl⟩)⟩
  have hVZ : Disjoint (V : Set X.toPiece) Z := by
    refine disjoint_left.2 fun x hx hxZ => ?_
    obtain ⟨i, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩⟩ := mem_iUnion.1 hxZ
    exacts [(h.notMem i hz).1 hx, (h.notMem i hz).2 hx]
  obtain ⟨n, Φ, hΦ⟩ := TwistedSpace.exists_ends hV hc₀ (isClosed_of_closure_subset fun x hx => by
    rcases (closure_union (s := (V : Set X.toPiece)) (t := {x | τ x ≤ c₀})).subset hx with hx | hx
    · rcases h.mem_or hx with h1 | ⟨i, z, hz, rfl | rfl⟩
      exacts [.inl h1, .inr (hc₀' _ (hZ' i z hz).1).le, .inr (hc₀' _ (hZ' i z hz).2).le]
    · exact .inr ((isClosed_le hτ continuous_const).closure_subset hx))
  have hUc' : IsCompact (U : Set W)ᶜ := by
    convert isCompact_iUnion fun i => K.isCompact_middle.image (hc i).contMDiff.continuous
    refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨i, x, hx, rfl⟩ := hUc y hy
      exact mem_iUnion_of_mem i ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact fun h => (hcU i x).1 h hx
  have hm' := hm.codRestrict hmw V hV hmV
  have hfill := Piece.isFilling_codRestrict hτ X.isEndSystem.isCompact_le hc₀' hVZ hUc' hmV hm'.1
    (fun O hO hZO => h.eventually_mem hc hcU hUc hmc hO fun i x hx =>
      (hZ' i x hx).imp (hZO ·) (hZO ·)) fun O hO hUO =>
        h.isClosed_rest hc hcU hmc hm.isOpenEmbedding.isOpenMap hO hUO
  have hd : ∀ z ∉ U, ∃ (y : W) (hy : y ∈ U), Joined z y ∧ ∀ t, ∃ x : X.toPiece.restrict V hV,
      t < τ (Subtype.val (p := (· ∈ V)) x) - c₀ ∧
        Joined (⟨m ⟨y, hy⟩, hmV _⟩ : X.toPiece.restrict V hV) x := fun z hz => by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) W
    obtain ⟨i, x, hx, rfl⟩ := hUc z hz
    obtain ⟨y, hy, hy'⟩ := (exists_near_middle hx ((hc i).contMDiff.continuous.continuousAt
      ((IsOpen.pathComponent (c i x)).mem_nhds (mem_pathComponent_self _)))).1
    refine ⟨c i y, (hcU i y).2 hy'.ne, hy, fun t => ?_⟩
    obtain ⟨v, hv, hv'⟩ := hE.exists_joined (fun g v => X.isEndSystem.smul g _) (t + c₀)
      (⟨m ⟨c i y, (hcU i y).2 hy'.ne⟩, hmV _⟩ : V)
    exact ⟨v, lt_sub_iff_add_lt.2 hv, hv'⟩
  obtain ⟨Y, ι, s, c₁, -, hι, hs, hιf, hsf, hιs, hιs', hY, hYt, hYm⟩ := hfill.exists_twistedSpace
    hΦ hd (X.isEndField.restrict V hV c₀) hw hw1 hwG hm'.2
  refine ⟨Y, ι, s, ⟨hι, hιf, fun i => ⟨hs.comp (hc i), hsf.comp (hcw i) hs (hc i)⟩,
    fun hij => ?_, fun i x hx hx' => ?_, fun i x hx hx' => ?_, fun y => ?_, fun i x hx => ?_,
      c₀ + c₁, fun x => ⟨?_, fun hx => ?_⟩⟩, hs, hsf, fun x => hιs x.1 x.2, fun x y hxy => ?_⟩
  · exact disjoint_range_iff.2 fun x y hxy => disjoint_range_iff.1 (hcd _ _ hij) x y
      (hs.injective hxy)
  · have h1 := (hcU i x).2 hx'.ne
    refine (congrArg ι (Subtype.ext ?_)).trans (hιs _ h1)
    exact ((hmc i x h1).1 hx').symm
  · have h1 := (hcU i x).2 hx'.ne'
    refine (congrArg ι (Subtype.ext ?_)).trans (hιs _ h1)
    exact ((hmc i x h1).2 hx').symm
  · rcases hY y with h1 | ⟨z, rfl⟩
    · exact .inl h1
    by_cases hz : z ∈ U
    · exact .inl ⟨_, hιs z hz⟩
    · obtain ⟨i, x, hx, rfl⟩ := hUc z hz
      exact .inr ⟨i, x, hx, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨h1, -⟩ := hιs' z _ hz
    exact (hcU i x).1 h1 hx
  · exact (hYt x).trans (congrArg lateTime (sub_sub _ _ _))
  · exact hYm x (lt_sub_iff_add_lt'.2 hx)
  · obtain ⟨h1, h2⟩ := hιs' x y hxy
    exact ⟨h1, congrArg Subtype.val h2⟩

end FurtherProofs.PropertyP.SurfaceNeck
