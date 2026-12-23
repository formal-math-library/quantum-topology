/-
Tori in a covering of a neck are replaced by a covering of the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.ConnectedTori
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.CharacterNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.PlugPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Regions
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubeCore
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubeSystem
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ExchangedNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UniformExchange

/-!
# The exchange of tori

A twisted space has the cyclic covering of a neck as a part.  Neighbourhoods of the tori over the
core of the band are replaced by the product of a torus and a covering of the plane.  Then the new
space has another covering of the neck as a part.  The numbers of the unions of one half with the
two products are proportional, and so are the numbers of both spaces.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.exists_change_core`: off the tori both coverings are the
  same.
* `FurtherProofs.PropertyP.BandedSurface.exists_isTubeMap_carriesField`: the neighbourhood of the
  tori in the neck around a surface of higher genus.
* `FurtherProofs.PropertyP.hasTrades_number`: the law for necks in which the sheets are separated.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace BandedSurface

variable {B : BandedSurface} {V : ℂ → ℂ} {hV : IsPlaneFun V} {k : ℕ} [NeZero k] {T : B.neck.Tube}
  {n : Fin 2 → ℤ} {τ : (torusHalf (.whole k) n).toPiece → B.piece isPlaneFun_one k}
  {Z : PuncturedPlane k} {τ' : (torusHalf Z n).toPiece → B.piece hV k}

/-- The tubes lie at bounded times. -/
theorem abs_time_le_of_mem_core {x : B.piece hV k} (hx : (B.base hV k x).proj ∈ T.core) :
    |B.time hV k x| ≤ 4 := by
  obtain ⟨p, -, hp⟩ := hx
  rw [time, ← hp]
  exact (congrArg abs (T.planeTime_point p)).trans_le (abs_tubeTime_lt _).le

/-- **Off the tori** over the core of the band both coverings are the same. -/
theorem exists_change_core (hT : T.band = B.band) (hτ : IsTubeMap T τ) (hτ' : IsTubeMap T τ')
    (hZ : ⇑Z.toFun = V) (hZ1 : Z.outerRoot = .const ℂ 1) :
    ∃ (f : B.piece isPlaneFun_one k → B.piece hV k) (g : B.piece hV k → B.piece isPlaneFun_one k),
      (∀ x, (B.base isPlaneFun_one k x).proj ∉ T.core → g (f x) = x ∧
        (B.base hV k (f x)).proj = (B.base isPlaneFun_one k x).proj ∧
        (B.base hV k (f x)).root = (B.base isPlaneFun_one k x).root) ∧
      (∀ y, (B.base hV k y).proj ∉ T.core → f (g y) = y ∧
        (B.base isPlaneFun_one k (g y)).proj = (B.base hV k y).proj) ∧
      Piece.IsPartOn g {y | (B.base hV k y).proj ∉ T.core} ∧
      ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∀ y, g (τ' ((torusHalf Z n).neck (t, y))) =
        τ ((torusHalf (.whole k) n).neck (t, y)) := by
  obtain ⟨f, hf, -⟩ := B.exists_change isPlaneFun_one hV k
  obtain ⟨g, hg, hg'⟩ := B.exists_change hV isPlaneFun_one k
  have hf1 := fun x (hx : (B.base isPlaneFun_one k x).proj ∉ T.core) =>
    hf x (hole_eq_of_notMem_core isPlaneFun_one hV hT hx)
  have hg1 := fun x (hx : (B.base hV k x).proj ∉ T.core) =>
    hg x (hole_eq_of_notMem_core hV isPlaneFun_one hT hx)
  have hbase : Continuous fun x => (B.base hV k x).proj :=
    isLocalDiffeomorph_proj_base.contMDiff.continuous
  refine ⟨f, g, fun x hx => ?_, fun y hy => ?_, hg' _ (T.isClosed_core.isOpen_compl.preimage hbase)
    (fun a x hx => ?_) fun x hx => hole_eq_of_notMem_core hV isPlaneFun_one hT hx, fun t ht y => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hf1 x hx
    obtain ⟨h4, h5, h6⟩ := hg1 (f x) (h1.symm ▸ hx)
    exact ⟨piece_ext (h4.trans h1) (h5.trans h2) fun i => (h6 i).trans (h3 i), h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := hg1 y hy
    obtain ⟨h4, h5, h6⟩ := hf1 (g y) (h1.symm ▸ hy)
    exact ⟨piece_ext (h4.trans h1) (h5.trans h2) fun i => (h6 i).trans (h3 i), h1⟩
  · show (B.base hV k (a • x)).proj ∉ T.core
    rwa [base_smul]
  · have h0 : 0 < t := by linarith [ht.1]
    have h1 : (B.base hV k (τ' ((torusHalf Z n).neck (t, y)))).proj ∉ T.core := fun h1 => by
      obtain ⟨z, hz, hzy⟩ := (hτ'.image_neckTime_le hT hZ).superset h1
      rw [hτ'.isPart.injective hzy] at hz
      have h2 : (torusHalf Z n).neckTime ((torusHalf Z n).neck (t, y)) = t :=
        (torusHalf Z n).isProductEnd.height (t, y) h0
      exact (h2.symm.trans_le hz).not_gt ht.1
    obtain ⟨h4, h5, h6⟩ := hτ'.neck_eq hτ hZ1.symm h0 y
    obtain ⟨h7, h8, h9⟩ := hg1 _ h1
    exact piece_ext (h7.trans h4.symm) (h8.trans h5.symm) fun i => (h9 i).trans (h6 i).symm

/-- The coordinates around the tori. -/
theorem IsTubeMap.base_sheetCoordinates (hτ : IsTubeMap T τ) (ζ : rootsOfUnity k ℂ)
    (p : (Fin 2 → ℝ) × ℂ) :
    (B.base isPlaneFun_one k (τ (sheetCoordinates n ζ p))).proj = T.point p ∧
      (B.base isPlaneFun_one k (τ (sheetCoordinates n ζ p))).root =
        (ζ : ℂˣ) * phaseRoot k p.2.re :=
  ⟨hτ.proj_base _, hτ.root_base _⟩

/-- **The tori over the core of the band** in the neck around a surface of higher genus: the frame
and the complex structure of the neck are those of the product. -/
theorem exists_isTubeMap_carriesField {K : SurfaceNeck} {G : B.piece isPlaneFun_one k → K.piece}
    {v : K → ℂ} (hK : K.IsModel B G v) (hT : T.band = B.band) (hT0 : T.slope = 0) {u : K → ℍ[ℝ]}
    (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hu1 : ∀ s, u s * u s = -1) :
    ∃ (n : Fin 2 → ℤ) (τ : (torusHalf (.whole k) n).toPiece → B.piece isPlaneFun_one k),
      IsTubeMap T τ ∧ Piece.CarriesField (G ∘ τ) (fun _ => unitI) fun x => u (K.base x).2 := by
  obtain ⟨n, hn⟩ := exists_isTorusSystem hT hT0 hK.isPart
  obtain ⟨τ, hτ⟩ := exists_isTubeMap isPlaneFun_one T hT (Z := .whole k) rfl n
  obtain ⟨φ, -, hφ, hφτ⟩ := (hn τ hτ).exists_isPart (J := fun x => u (K.base x).2)
    (hu.comp (contMDiff_snd.comp SurfaceNeck.contMDiff_base)) (fun x => hu1 _)
    (fun g x => by rw [SurfaceNeck.base_smul]) fun ζ s s' z hs => by
      obtain ⟨h1, h2⟩ := hτ.base_sheetCoordinates ζ (s, z)
      obtain ⟨h3, h4⟩ := hτ.base_sheetCoordinates ζ (s', z)
      refine congrArg u (hK.base_eq _ _ ?_ (h2.trans h4.symm))
      rw [h1, h3]
      exact congrArg (fun t => T.band (t, z.re)) hs
  have h : φ = G ∘ τ := funext fun x => by
    obtain ⟨ζ, p, rfl⟩ := (isTorusAtlas_sheetCoordinates n).exists_eq x
    exact hφτ ζ p
  exact ⟨n, τ, hτ, h ▸ hφ⟩

end BandedSurface

/-- **The law for necks in which the sheets are separated.** -/
theorem hasTrades_number : HasTrades number := by
  intro K B k _ G v U hU u hK hu hu1
  obtain ⟨Z, hZ, hZ1, -⟩ := hU.exists_puncturedPlane k
  obtain ⟨T, hT, hT0⟩ := B.neck.exists_tube B.isAnnularBand (a := 0)
    ⟨0, continuous_const, by simp, fun t => by simp [BandedSurface.neck]⟩ odd_one B.hasDegree
  obtain ⟨m, τ, hτ, hφu⟩ := BandedSurface.exists_isTubeMap_carriesField hK hT hT0 hu hu1
  obtain ⟨τ', hτ'⟩ := BandedSurface.exists_isTubeMap hU.isPlaneFun T hT hZ m
  obtain ⟨f, g, hfg, hgf, hg, hgn⟩ := BandedSurface.exists_change_core hT hτ hτ' hZ hZ1
  have hC := hτ.image_neckTime_le hT rfl
  have hC' := hτ'.image_neckTime_le hT hZ
  have hφ := hK.isPart.comp hτ.isPart
  have hGC : IsCompact (G '' {x | |B.time isPlaneFun_one k x| ≤ 4}) :=
    (BandedSurface.isCompact_abs_time_le le_rfl).image hK.isPart.contMDiff.continuous
  have hφC : range (G ∘ τ) ⊆ G '' {x | |B.time isPlaneFun_one k x| ≤ 4} := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨ζ, p, rfl⟩ := (isTorusAtlas_sheetCoordinates m).exists_eq x
    refine ⟨_, ?_, rfl⟩
    rw [mem_ofPred, BandedSurface.time, (hτ.base_sheetCoordinates ζ p).1, T.planeTime_point]
    exact (abs_tubeTime_lt _).le
  have hg' : Piece.IsPartOn (G ∘ g) (τ' '' {x | (torusHalf Z m).neckTime x ≤ 1 / 4})ᶜ := by
    rw [hC']
    exact (Piece.isPartOn_univ.2 hK.isPart).comp hg fun _ _ => trivial
  have hg1 : (G ∘ g) '' (τ' '' {x | (torusHalf Z m).neckTime x ≤ 1 / 4})ᶜ =
      ((G ∘ τ) '' {x | (torusHalf (.whole k) m).neckTime x ≤ 1 / 4})ᶜ := by
    rw [image_comp, image_comp, hC, hC', ← image_compl_eq ⟨hK.isPart.injective, hK.surjective⟩]
    refine congrArg _ (Subset.antisymm ?_ fun x hx => ?_)
    · rintro _ ⟨y, hy, rfl⟩ h
      exact hy ((congrArg (· ∈ T.core) (hgf y hy).2).mp h)
    · obtain ⟨h1, h2, -⟩ := hfg x hx
      exact ⟨f x, fun h => hx ((congrArg (· ∈ T.core) h2).mp h), h1⟩
  obtain ⟨F, hF, hFt, w, h⟩ := exists_uniform_exchange (f := slicesFrame k) (A := slicesTurn m)
    (R := torusHalf (.whole k) m) (R' := torusHalf Z m) rfl
    (fun u hu hu1 hug => (isTorusAtlas_sheetCoordinates m).exists_isUnitHomotopy hu hu1 hug) hφ hφu
    hGC hφC hτ'.isPart hg' hg1 fun t ht y => congrArg G (hgn t ht y)
  refine ⟨f, F, hF, hFt, w, fun x hx => ?_, fun X κ hX hκ hκu => ?_⟩
  · exact (hfg x fun h => (BandedSurface.abs_time_le_of_mem_core h).not_gt hx).2
  have hκφ := hκ.comp hφ
  obtain ⟨L, l, hL⟩ := X.exists_isComplement_torusHalf hκφ (hκu.comp hφu hκ hφ)
  obtain ⟨X', i, j, hX'⟩ := L.exists_isUnion (torusHalf Z m) le_rfl
  have hX'c := hL.isConnected_torusHalf hκφ hX' hX
  obtain ⟨Y, ν, κ', ι, ⟨hν, hνs, hνK⟩, hκ', hκ'w, hκ'τ, hι, hι1, hκι, hιl, hιV⟩ :=
    h hκ hκu hL hX'
  let V : Opens X.toPiece := ⟨(κ '' (G '' {x | |B.time isPlaneFun_one k x| ≤ 4}))ᶜ,
    (hGC.image hκ.contMDiff.continuous).isClosed.isOpen_compl⟩
  have hV (g : Fin 2 → ℤˣ) : ∀ x ∈ V, g • x ∈ V := by
    rintro x hx ⟨_, ⟨y, hy, rfl⟩, hyx⟩
    refine hx ⟨_, ⟨g⁻¹ • y, ?_, hK.isPart.map_smul _ _⟩, by rw [hκ.map_smul, hyx, inv_smul_smul]⟩
    rwa [mem_ofPred, B.time_smul]
  have hVφ : Disjoint (V : Set X.toPiece) (range (κ ∘ G ∘ τ)) :=
    disjoint_compl_left.mono_right ((range_comp κ (G ∘ τ)).subset.trans (image_mono hφC))
  obtain ⟨h2, h3⟩ := hιV V hV disjoint_compl_left
  have hκf (x) (hx : (B.base isPlaneFun_one k x).proj ∉ T.core) : ι (κ (G x)) = κ' (f x) := by
    obtain ⟨h4, h5, -⟩ := hfg x hx
    refine (congrArg (fun x => ι (κ (G x))) h4.symm).trans (hκι (f x) ?_).symm
    rw [hC']
    exact fun h => hx ((congrArg (· ∈ T.core) h5).mp h)
  refine ⟨Y, κ', V, hV, fun x : V => ι x, (hν.isConnected_iff hνs).1 hX'c,
    ⟨h2.isPart, hκ', h2.carriesField fun x => h3 _ x.2, ?_, ?_, fun x hx => ?_,
      ⟨0, fun x _ => ⟨1, one_mem _, fun i => (h2.mfderiv_frame i x).trans
        (by simp [Matrix.one_apply])⟩⟩, ?_⟩, hκ'w, 1, one_pos, fun y hy => ?_⟩
  · exact congrArg compl (image_comp κ G _).symm
  · refine (image_eq_range ι V).symm.trans (Subset.antisymm ?_ fun z hz => ?_)
    · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      have h4 : x ∉ κ '' ((G ∘ τ) '' {x | (torusHalf (.whole k) m).neckTime x ≤ 1 / 4}) :=
        fun h => hx (image_mono ((image_subset_range _ _).trans hφC) h)
      have h5 : y ∉ τ' '' {x | (torusHalf Z m).neckTime x ≤ 1 / 4} :=
        fun h => hι1.subset (mem_image_of_mem ι h4) ⟨y, h, hyx⟩
      have h6 : x = κ (G (g y)) := by
        refine hι.injOn h4 (fun h => ?_) (hyx.symm.trans (hκι y h5))
        exact hg1.subset ⟨y, h5, rfl⟩ ((hκ.injective.mem_set_image).1 h)
      refine hx ⟨_, ⟨g y, ?_, rfl⟩, h6.symm⟩
      rw [hC'] at h5
      exact (congrArg (fun w : ℂ × B => |planeTime w.1| ≤ 4) (hgf y h5).2).mpr hy
    · have h4 : z ∉ κ' '' (τ' '' {x | (torusHalf Z m).neckTime x ≤ 1 / 4}) := fun h => by
        rw [hC'] at h
        exact hz (image_mono (fun y => BandedSurface.abs_time_le_of_mem_core) h)
      obtain ⟨x, hx, rfl⟩ := hι1.superset h4
      refine ⟨x, ?_, rfl⟩
      rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have h5 : (B.base isPlaneFun_one k y).proj ∉ T.core := fun h => by
        refine hx ⟨_, ?_, rfl⟩
        rw [image_comp, hC]
        exact ⟨y, h, rfl⟩
      refine hz ⟨f y, ?_, (hκf y h5).symm⟩
      exact (congrArg (fun w : ℂ × B => |planeTime w.1| ≤ 4) (hfg y h5).2.1).mpr hy
  · exact hκf x fun h => hx ⟨_, ⟨x, BandedSurface.abs_time_le_of_mem_core h, rfl⟩, rfl⟩
  · refine hL.exists_number_eq_mul isInvariant_number hX hX' hX'c hν hνs hνK hVφ hιl
      fun X₁ i₁ j₁ h₁ hX₁ => ?_
    obtain ⟨W, b, C, hW, hWg, hC, hWC, hWs, hWw⟩ := B.exists_regions hX (hκ.comp hK.isPart) hκφ
      (Ψ := fun ζ p => τ (sheetCoordinates m ζ p)) (fun ζ p => rfl) (l := T.sign) (a := T.slope)
      (fun ζ p => hT ▸ hτ.base_sheetCoordinates ζ p) hL
    refine TwistedHalf.HasCharacters.exists_forall_number_eq (U := l ⁻¹' V)
      ⟨hW, hWg, hC, hWC, fun x hx => ?_, fun x hx => hWs x fun h => hx ?_, hWw⟩ h₁ hX' hX₁ hX'c
    · rw [hL.neckTime_eq x (disjoint_left.1 hVφ hx)]
      norm_num
    · rwa [← image_comp]
  · obtain ⟨x, hx, rfl⟩ : y ∈ τ' '' {x | (torusHalf Z m).neckTime x ≤ 1 / 4} := by
      rw [hC']
      by_contra h4
      refine hy.ne ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne k)).1 ?_)
      rw [← norm_pow, RootSpace.root_pow,
        BandedSurface.hole_eq_of_notMem_core isPlaneFun_one hU.isPlaneFun hT h4, B.hole_one_apply]
      exact Circle.norm_coe _
    refine ⟨1, one_mem _, fun a => ?_⟩
    rw [(hκ'τ x (lt_of_le_of_lt hx (by norm_num))).2 a]
    simp [Matrix.one_apply]

end FurtherProofs.PropertyP
