/-
Links of closed 3-manifolds in which two strands of a cylinder cross.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.StickPictures
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CrossedPlaces
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PictureField

/-!
# Links with a crossing of two strands

A 3-manifold with a tangle, the cylinder over a surface with one banded point and a test are glued.
Two neighbouring strands of the cylinder cross, or they are straight, or they turn back.  These
three links are a crossing and its smoothings.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_crossedLinks`: the links.
-/

noncomputable section

open BordismB Filter Function GilmerMasbaum Manifold FurtherTheorems.IntegralForm Set
open Canon (FramedLink)
open Canon.Skein (AgreesWith IsPositiveEmbedding bend crossingModel localPiece modelBox
  smoothingModelA smoothingModelB vertical)
open Canon.Skein.BoxAlgebra (IsFieldAlong flatPt)
open Canon.Skein.LineKink (Space)
open FurtherNotions.PointAction (IsThrough)
open WRT (BandedPoints IsSwept PointFilling)
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.GraphLikeBasis

/-! ### Agreement with a model -/

section Agreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {k k' : Fin n}

/-- The straight strands off the coordinates round the crossing of `k` and `k'`. -/
def restLines (k k' : Fin n) : Set Space :=
  {c | |c 1| ≤ 24 ∧ (c 2 = 0 ∧ ∃ r, c 0 = strandPlace n r 0) ∧
    c ∉ crossMap (strandPlace n k 0) (strandPlace n k' 0) '' modelBox}

/-- A link which is the image `G` of a piece of space agrees with the model of this piece round the
crossing. -/
theorem IsCrossPiece.agreesWith {D T : Set Space} (h : IsCrossPiece k k' D T) {φ : Space → M}
    {G : Space → TangentBundle I M} {O : Set (TangentBundle I M)}
    (hG : ∀ p ∈ modelBox, G (crossMap (strandPlace n k 0) (strandPlace n k' 0) p) =
      tangentMap (𝓡 3) I φ ⟨p, vertical⟩)
    (hinj : ∀ c c', |c 1| ≤ 24 → |c' 1| ≤ 24 → (G c).proj = (G c').proj → c = c')
    (hO : ∀ z ∈ O, ∀ p ∈ modelBox, z.proj ≠ φ p) {L : FramedLink I M}
    (hL : L.support = O ∪ G '' {c | c ∈ T ∧ |c 1| ≤ 24}) :
    AgreesWith φ (O ∪ G '' restLines k k') D L := by
  have hlev : ∀ p ∈ modelBox,
      |crossMap (strandPlace n k 0) (strandPlace n k' 0) p 1| ≤ 24 := fun p hp => by
    obtain ⟨a1, a2⟩ := abs_lt.1 (hp 0)
    obtain ⟨b1, b2⟩ := abs_lt.1 (hp 1)
    exact abs_le.2 ⟨by show -24 ≤ 7 / 2 + (p 0 + p 1); linarith,
      by show 7 / 2 + (p 0 + p 1) ≤ 24; linarith⟩
  have hproj : ∀ p ∈ modelBox,
      (G (crossMap (strandPlace n k 0) (strandPlace n k' 0) p)).proj = φ p := fun p hp =>
    congrArg Bundle.TotalSpace.proj (hG p hp)
  refine ⟨disjoint_left.2 ?_, hL.trans ?_⟩
  · rintro _ ⟨_, hz | ⟨c, hc, rfl⟩, rfl⟩ ⟨p, hp, e⟩
    · exact hO _ hz p hp e.symm
    · exact hc.2.2 ⟨p, hp, hinj _ _ (hlev p hp) hc.1 ((hproj p hp).trans e)⟩
  · rw [union_assoc]
    refine congrArg _ (Subset.antisymm ?_ (union_subset ?_ ?_))
    · rintro _ ⟨c, ⟨hc, hv⟩, rfl⟩
      by_cases hB : c ∈ crossMap (strandPlace n k 0) (strandPlace n k' 0) '' modelBox
      · obtain ⟨p, hp, rfl⟩ := hB
        exact .inr ⟨p, ⟨(h.inside p hp).1 hc, hp⟩, (hG p hp).symm⟩
      · exact .inl ⟨c, ⟨hv, (h.outside c hB hv).1 hc, hB⟩, rfl⟩
    · rintro _ ⟨c, ⟨hv, hc, hB⟩, rfl⟩
      exact ⟨c, ⟨(h.outside c hB hv).2 hc, hv⟩, rfl⟩
    · rintro _ ⟨p, ⟨hD, hp⟩, rfl⟩
      exact ⟨_, ⟨(h.inside p hp).2 hD, hlev p hp⟩, hG p hp⟩

end Agreement

/-! ### The vertical field along moving strips -/

/-- The strip of space which moves parallel to the first axis. -/
def spaceStrip (w : ℝ) (ξ η : ℝ → ℝ) (q : ℝ × ℝ) : Space :=
  !₂[ξ (runLevel q.1) - w * q.2, runLevel q.1, η (runLevel q.1)]

theorem isFieldAlong_spaceStrip {w : ℝ} {ξ η : ℝ → ℝ} (hw : w ≠ 0) (hξ : ContDiff ℝ ∞ ξ)
    (hη : ContDiff ℝ ∞ η) (σ : ℝ) :
    IsFieldAlong (𝓡 3) (spaceStrip w ξ η) σ fun _ => vertical := by
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ => runLevel q.1 := contDiff_runLevel.comp contDiff_fst
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ξ (runLevel q.1) - w * q.2 :=
    (hξ.comp hl).sub (contDiff_const.mul contDiff_snd)
  have hc : ContDiff ℝ ∞ (spaceStrip w ξ η) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [h0, hl, hη.comp hl]
  refine ⟨hc.contMDiff.contMDiffAt, ?_, ?_⟩
  · exact (Bundle.contMDiffAt_totalSpace (f := fun s : ℝ =>
      (⟨spaceStrip w ξ η (s, 0), vertical⟩ : TangentBundle (𝓡 3) Space))).2
        ⟨(hc.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt,
          (contMDiffAt_const (c := (vertical : Space))).congr_of_eventuallyEq
            (Eventually.of_forall fun s => by simp)⟩
  · obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ →L[ℝ] Space, D = fderiv ℝ (spaceStrip w ξ η) (σ, 0) := ⟨_, rfl⟩
    have hi : ∀ (i : Fin 3) (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ),
        HasFDerivAt (fun q => spaceStrip w ξ η q i) L (σ, 0) → D v i = L v := fun i L v hL =>
      hD ▸ congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T v) (((EuclideanSpace.proj i : Space →L[ℝ]
        ℝ).hasFDerivAt.comp _ (hc.differentiable (by simp) _).hasFDerivAt).unique hL)
    have hf : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasFDerivAt (fun q : ℝ × ℝ => f q.1)
        (deriv f σ • ContinuousLinearMap.fst ℝ ℝ ℝ) (σ, 0) := fun {f} hf =>
      (hf.differentiable (by simp) σ).hasDerivAt.comp_hasFDerivAt (σ, 0)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := ((σ, 0) : ℝ × ℝ)))
    have h1 : ∀ v, D v 1 = deriv runLevel σ * v.1 := fun v => hi 1 _ v (hf contDiff_runLevel)
    have h2 : ∀ v, D v 2 = deriv (η ∘ runLevel) σ * v.1 := fun v =>
      hi 2 _ v (hf (hη.comp contDiff_runLevel))
    have h3 : ∀ v, D v 0 = deriv (ξ ∘ runLevel) σ * v.1 - w * v.2 := fun v =>
      hi 0 _ v ((hf (hξ.comp contDiff_runLevel)).sub
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((σ, 0) : ℝ × ℝ))).const_mul w))
    have key : LinearIndependent ℝ ![D (1, 0), D (0, 1), vertical] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_three] at ha
      have e := fun i : Fin 3 => congrArg (fun v : Space => v i) ha
      have e0 : a 0 * D (1, 0) 0 + a 1 * D (0, 1) 0 + a 2 * vertical 0 = 0 := e 0
      have e1 : a 0 * D (1, 0) 1 + a 1 * D (0, 1) 1 + a 2 * vertical 1 = 0 := e 1
      have e2 : a 0 * D (1, 0) 2 + a 1 * D (0, 1) 2 + a 2 * vertical 2 = 0 := e 2
      simp only [h1, h2, h3, vertical] at e0 e1 e2
      have a0 : a 0 = 0 := by simpa [(deriv_runLevel_pos σ).ne'] using e1
      have a1 : a 1 = 0 := by simpa [a0, hw] using e0
      have a2 : a 2 = 0 := by simpa [a0] using e2
      intro i
      fin_cases i
      exacts [a0, a1, a2]
    rw [hD, ← mfderiv_eq_fderiv] at key
    exact key

/-- The box of space round the strands and their crossing. -/
def crossBox : Set Space := {p | ∀ j, |p j| ≤ 20}

theorem isCompact_crossBox : IsCompact crossBox := by
  have h := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage
    (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (-20 : ℝ)) (b := 20))
  convert h using 1
  exact Set.ext fun p => ⟨fun h j _ => abs_le.1 (h j), fun h j => abs_le.2 (h j (mem_univ j))⟩

/-- A field may be made vertical in the box. -/
theorem exists_boxField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ψ : Space → M} (hψ : Injective ψ) (V : M → E) :
    ∃ V' : M → E, (∀ p ∈ crossBox, V' (ψ p) = mfderiv (𝓡 3) I ψ p vertical) ∧
      ∀ z, z ∉ ψ '' crossBox → V' z = V z := by
  classical
  refine ⟨fun z => if h : ∃ p ∈ crossBox, ψ p = z then mfderiv (𝓡 3) I ψ h.choose vertical else V z,
    fun p hp => ?_, fun z hz => dif_neg hz⟩
  have h : ∃ q ∈ crossBox, ψ q = ψ p := ⟨p, hp, rfl⟩
  exact (dif_pos h).trans (by rw [hψ h.choose_spec.2])

/-! ### The coordinates of the cylinder -/

section Levels

variable {S : ClosedOrientedManifold 2} {θ : ℝ → ℝ} {e : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- The coordinates of the cylinder over a surface given by coordinates `e` of the surface, with the
levels `θ`. -/
def levelMap (θ : ℝ → ℝ) (e : EuclideanSpace ℝ (Fin 2) → S.carrier) (c : Space) :
    (cylinder S).carrier :=
  (cylinderDiffeomorph S).symm
    (projIcc 0 1 zero_le_one (θ (c 1)), e !₂[(c 0 - 3) / (3 / 2), c 2])

theorem levelMap_injective (hθ : IsPictureLevels θ 1) (he : Injective e) {c c' : Space}
    (hc : |c 1| ≤ 24) (hc' : |c' 1| ≤ 24) (h : levelMap θ e c = levelMap θ e c') : c = c' := by
  obtain ⟨-, -, hanti, hI⟩ := hθ.bounds
  obtain ⟨h1, h2⟩ := Prod.mk.inj ((cylinderDiffeomorph S).symm.injective h)
  have e1 := hanti.injOn (abs_le.1 hc) (abs_le.1 hc') (by
    have := congrArg Subtype.val h1
    rwa [projIcc_of_mem _ (hI _ (abs_le.1 hc)), projIcc_of_mem _ (hI _ (abs_le.1 hc'))] at this)
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (he h2)
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (he h2)
  ext k
  fin_cases k
  exacts [by simpa using e0, e1, by simpa using e2]

theorem levelMap_eq_stripMap (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v))
    {c : Space} (hc : |c 1| ≤ 22) : levelMap θ e c = stripMap e c := by
  rw [stripMap_apply, levelMap, hθτ _ (abs_le.1 hc)]

theorem movedStrip_eq_levelMap {w : ℝ} {ξ η : ℝ → ℝ} (q : ℝ × ℝ) :
    movedStrip θ e w ξ η q = levelMap θ e (spaceStrip w ξ η q) := rfl

theorem levelMap_flatPt {S : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count}
    {e : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (he : ∀ t ∈ Icc (-1 : ℝ) 1, e !₂[t, 0] = P.interval i t) {z : ℝ × ℝ}
    (hz : z.1 ∈ Icc (3 / 2 : ℝ) (9 / 2)) : levelMap θ e (flatPt z) = pictureChart P θ i z := by
  rw [pictureChart, ← he _ (window_arg_mem hz)]
  rfl

end Levels

/-! ### The links -/

/-- A union over one index. -/
theorem iUnion_of_forall_eq {ι α : Type*} {i : ι} (h : ∀ l, l = i) (f : ι → Set α) :
    ⋃ l, f l = f i :=
  Subset.antisymm (iUnion_subset fun l => by rw [h l]) (subset_iUnion f i)

variable {S : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count}

/-- The strands of the point `i` in the cylinder, of which `k'` passes over `k`, in coordinates `e`
of the surface round this point. -/
def crossedStrip (θ : ℝ → ℝ) (e : EuclideanSpace ℝ (Fin 2) → S.surface.carrier)
    (k k' r : Fin (P.colour i)) : ℝ × ℝ → (cylinder S.surface).carrier :=
  movedStrip θ e (halfWidth (P.colour i)) (crossPlace k k' r) (crossHeight k' r)

section System

variable {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
  {e : EuclideanSpace ℝ (Fin 2) → S.surface.carrier} (he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e)
  (hei : Injective e) (hE : ∀ t ∈ Icc (-1 : ℝ) 1, e !₂[t, 0] = P.interval i t) (hP : ∀ l, l = i)
  {k k' : Fin (P.colour i)} (hk : (k : ℕ) + 1 = k')
include hθ he hei hE hP hk

/-- The strands of which two cross run through the cylinder. -/
theorem isThroughSystem_crossedStrip :
    IsThroughSystem P P (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier))
      (crossedStrip θ e k k') :=
  isThroughSystem_movedStrip (π := Equiv.swap k k') hP hθ he hei hE contDiff_crossPlace
    contDiff_crossHeight (fun r v hv => crossPlace_of_le r (by linarith))
    (fun r v hv => crossPlace_of_ge r (by linarith))
    fun v r r' t ht t' ht' => eq_of_crossPlace_eq hk v r r' ht ht'

/-- The strands of which two cross are a tangle which runs through the cylinder. -/
theorem isThrough_crossedStrip :
    IsThrough P P (cylinder S.surface) (Skein.arcSet (crossedStrip θ e k k')) :=
  isThrough_movedStrip (π := Equiv.swap k k') hP hθ hE
    (fun r v hv => crossPlace_of_le r (by linarith))
    (fun r v hv => crossPlace_of_ge r (by linarith))
    (isThroughSystem_crossedStrip hθ he hei hE hP hk)

end System

section Field

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]

/-- **A field along the strands which cross**: it is vertical in the box round the crossing and
along the strip of the point, and beyond it is one along the straight strands. -/
theorem isFieldAlong_crossedStrand {θ : ℝ → ℝ}
    (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v))
    {e : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (he : ∀ t ∈ Icc (-1 : ℝ) 1, e !₂[t, 0] = P.interval i t) {k k' : Fin (P.colour i)}
    (hk : (k : ℕ) + 1 = k') {Ψ : (cylinder S.surface).carrier → M₁} {V' : M₁ → E₁}
    (hψ : ContMDiff (𝓡 3) I₁ ∞ (Ψ ∘ stripMap e))
    (hψd : ∀ p, Injective (mfderiv (𝓡 3) I₁ (Ψ ∘ stripMap e) p))
    (hbox : ∀ p ∈ crossBox, V' (Ψ (stripMap e p)) = mfderiv (𝓡 3) I₁ (Ψ ∘ stripMap e) p vertical)
    (hup : ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2),
      V' (Ψ (stripMap e (flatPt z))) = mfderiv (𝓡 3) I₁ (Ψ ∘ stripMap e) (flatPt z) vertical)
    (hflat : ∀ {f : ℝ × ℝ → ℝ × ℝ} {σ : ℝ}, ContDiffAt ℝ ∞ f (σ, 0) →
      Injective (fderiv ℝ f (σ, 0)) → (f (σ, 0)).2 ∈ Ioo (-24 : ℝ) 24 → 21 < |(f (σ, 0)).2| →
      (∃ r, (f (σ, 0)).1 = strandPlace (P.colour i) r 0) →
      IsFieldAlong I₁ (fun q => Ψ (pictureChart P θ i (f q))) σ V') (r : Fin (P.colour i)) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    IsFieldAlong I₁ (fun q => Ψ (crossedStrip θ e k k' r q)) σ V' := by
  have hw := (halfWidth_pos k).ne'
  have hlσ : runLevel σ ∈ Ioo (-24 : ℝ) 24 :=
    ⟨runLevel_zero ▸ strictMono_runLevel hσ.1, runLevel_one ▸ strictMono_runLevel hσ.2⟩
  have hlc : Continuous runLevel := contDiff_runLevel.continuous
  set c := spaceStrip (halfWidth (P.colour i)) (crossPlace k k' r) (crossHeight k' r) with hc
  have hc0 : ∀ s, c (s, 0) 0 = crossPlace k k' r (runLevel s) := fun s => by simp [hc, spaceStrip]
  rcases lt_or_ge |runLevel σ| (43 / 2) with hlt | hge
  · refine ((isFieldAlong_spaceStrip hw (contDiff_crossPlace (k := k) (k' := k') r)
      (contDiff_crossHeight (k' := k') r) σ).map hψ (hψd _) (W' := V') ?_).of_germ ?_
    · filter_upwards [hlc.abs.continuousAt.eventually_lt continuousAt_const hlt] with s hs
      rcases le_or_gt |runLevel s| 20 with h | h
      · refine hbox _ fun j => ?_
        obtain ⟨h1, h2⟩ := abs_crossPlace_le hk r (runLevel s)
        fin_cases j
        exacts [(hc0 s).symm ▸ h1, h, h2]
      · obtain ⟨r', hr'⟩ := exists_crossPlace_eq (k := k) (k' := k') r h
        obtain ⟨h1, h2⟩ := hr'.self_of_nhds
        have e1 : c (s, 0) = flatPt (strandPlace _ r' 0, runLevel s) := by
          ext j
          fin_cases j
          exacts [(hc0 s).trans h1, rfl, h2]
        have := hup (strandPlace _ r' 0, runLevel s)
          ⟨strandPlace_mem r' (by norm_num), abs_le.1 hs.le⟩
        rw [← e1] at this
        exact this
    · filter_upwards [(hlc.comp continuous_fst).abs.continuousAt.eventually_lt
        continuousAt_const (show |runLevel (σ, (0 : ℝ)).1| < 22 by linarith)] with q hq
      exact congrArg Ψ (levelMap_eq_stripMap (c := c q) hθτ hq.le)
  · obtain ⟨r', hr'⟩ := exists_crossPlace_eq (k := k) (k' := k') r
      (v₀ := runLevel σ) (by linarith)
    have hl : HasFDerivAt (fun q : ℝ × ℝ => runLevel q.1)
        (deriv runLevel σ • ContinuousLinearMap.fst ℝ ℝ ℝ) (σ, 0) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := runLevel) (σ, 0)
        (contDiff_runLevel.differentiable (by simp) σ).hasDerivAt
        (hasFDerivAt_fst (𝕜 := ℝ) (p := ((σ, 0) : ℝ × ℝ)))
    have hf : HasFDerivAt (fun q : ℝ × ℝ => (strandPlace _ r' 0 - halfWidth (P.colour i) * q.2,
        runLevel q.1)) ((-(halfWidth (P.colour i) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (deriv runLevel σ • ContinuousLinearMap.fst ℝ ℝ ℝ)) (σ, 0) :=
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := ((σ, 0) : ℝ × ℝ))).const_mul _).const_sub _).prodMk hl
    refine (hflat (f := fun q => (strandPlace _ r' 0 - halfWidth (P.colour i) * q.2,
      runLevel q.1)) (σ := σ) ?_ ?_ hlσ (by show 21 < |runLevel σ|; linarith)
      ⟨r', by simp⟩).of_germ ?_
    · exact ((contDiff_const.sub (contDiff_const.mul contDiff_snd)).prodMk
        (contDiff_runLevel.comp contDiff_fst)).contDiffAt
    · rw [hf.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : -(halfWidth (P.colour i) * v.2) = 0 := congrArg Prod.fst hv
      have h2 : deriv runLevel σ * v.1 = 0 := congrArg Prod.snd hv
      exact Prod.ext ((mul_eq_zero.1 h2).resolve_left (deriv_runLevel_pos σ).ne')
        ((mul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left hw)
    · have ht : ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), q.2 ∈ Icc (-1 : ℝ) 1 :=
        continuous_snd.continuousAt.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [ht, (hlc.comp continuous_fst).continuousAt.eventually hr'] with q hq hq'
      refine congrArg Ψ ((congrArg (levelMap θ e) (?_ : c q = flatPt _)).trans
        (levelMap_flatPt he ?_))
      · ext j
        fin_cases j
        exacts [congrArg (· - _) hq'.1, rfl, hq'.2]
      · have := strandPlace_mem r' (t := -q.2) ⟨neg_le_neg hq.2, neg_le.1 hq.1⟩
        rwa [strandPlace_eq, mul_neg, ← sub_eq_add_neg] at this

end Field

/-- **Two strands of the cylinder cross, are straight or turn back.**  The three links of the
glued manifold are a crossing and its smoothings. -/
theorem exists_crossedLinks {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
    (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v))
    {E : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (hEs : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t)
    (hP : ∀ l, l = i) {k k' : Fin (P.colour i)} (hk : (k : ℕ) + 1 = k') {N M : ℕ}
    {b : Fin N → ℝ × ℝ → ℝ × ℝ} {a : Fin M → ℝ × ℝ → ℝ × ℝ}
    (hT : IsFlatPicture (P.colour i) (P.colour i) (turnbackLines (P.colour i) k k') b a)
    (F : PointFilling P) (t : PointFilling.Test P) (WZ : ExtendedBordismB F.1.1 S)
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier}
    {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      WZ j₁ j₂) (hg : WZ.IsGluing t.2.1 X g₁ g₂) :
    ∃ L LA LB : FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier,
      Canon.Skein.IsKauffmanTriple (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
        L LA LB ∧
      IsSwept X L (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' Skein.arcSet (crossedStrip θ (E i) k k')) ∪
        g₂ '' t.2.2.1) ∧
      IsSwept X LA (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' P.strands) ∪ g₂ '' t.2.2.1) ∧
      IsSwept X LB (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (pictureChart P θ i ''
        (Skein.bandSet b ∪ Skein.arcSet a))) ∪ g₂ '' t.2.2.1) := by
  have hφ := fun l => isPositiveEmbedding_stripMap (hEs l).contMDiff (hEi l) (hEo l)
  have hφI : ∀ l p, (𝓡∂ (2 + 1)).IsInteriorPoint (stripMap (E l) p) := fun l p =>
    FurtherNotions.PointAction.isInteriorPoint_spotMap _
  have hφd : Pairwise fun l l' => Disjoint (range (stripMap (E l))) (range (stripMap (E l'))) :=
    fun l l' h => (FurtherNotions.PointAction.disjoint_range_spotMap (hEd h)).mono
      (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  obtain ⟨O, V, hV⟩ := exists_framesThrough P (θ := fun _ => θ) (fun _ => hθ) hφ hφd hφI
    (fun l z hz => stripMap_flatPt (hE l) hz.1 (hθτ _ hz.2).symm) P.colour P.colour F t WZ hj hg
  set Ψ : (cylinder S.surface).carrier → X.toBordismB.toOther.carrier :=
    X.toBordismB.toOtherDiffeomorph ∘ g₁ ∘ j₂
  have hΨi : Injective Ψ := X.toBordismB.toOtherDiffeomorph.injective.comp
    (hg.1.injective_left.comp hj.1.injective_right)
  set ψ : Space → X.toBordismB.toOther.carrier := Ψ ∘ stripMap (E i) with hψ
  have hψp : IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ψ :=
    (isPositiveEmbedding_through hj.1 hg.1 (hφ i) (hφI i)).2
  have hψd : ∀ p, Injective (mfderiv (𝓡 3) (Canon.collarModel 2) ψ p) := fun p => by
    have h := (isPositiveEmbedding_through hj.1 hg.1 (hφ i) (hφI i)).1
    exact injective_mfderiv_comp (g := X.toBordismB.toOtherDiffeomorph)
      (f := g₁ ∘ j₂ ∘ stripMap (E i))
      ((X.toBordismB.toOtherDiffeomorph.contMDiff _).mdifferentiableAt (by simp))
      (h.2.1.mdifferentiableAt (by simp)) (X.toBordismB.injective_mfderiv_toOtherDiffeomorph _)
      (Skein.OtherBridge.preserves_of_isPositiveEmbedding h p).bijective_mfderiv.1
  have hw := (halfWidth_pos k).ne'
  -- the field, upright in the box
  obtain ⟨V', hbox, hoff⟩ := exists_boxField (Canon.collarModel 2) hψp.1.injective V
  have hlev : ∀ {c : Space}, |c 1| ≤ 22 → Ψ (levelMap θ (E i) c) = ψ c := fun hc =>
    congrArg Ψ (levelMap_eq_stripMap hθτ hc)
  have hbox1 : ∀ {c : Space}, c ∈ crossBox → |c 1| ≤ 22 := fun hc => (hc 1).trans (by norm_num)
  have hpic : ∀ {z : ℝ × ℝ}, z ∈ pictureWindow →
      levelMap θ (E i) (flatPt z) = pictureChart P θ i z := fun hz => levelMap_flatPt (hE i) hz.1
  have hup : ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2),
      V' (ψ (flatPt z)) = mfderiv (𝓡 3) (Canon.collarModel 2) ψ (flatPt z) vertical := by
    intro z hz
    by_cases hK : ψ (flatPt z) ∈ ψ '' crossBox
    · obtain ⟨p, hp, e⟩ := hK
      exact hbox _ (hψp.1.injective e ▸ hp)
    · exact (hoff _ hK).trans (hV.upright i z hz)
  have hVV : ∀ z ∈ pictureWindow,
      V' (Ψ (pictureChart P θ i z)) = V (Ψ (pictureChart P θ i z)) := by
    intro z hz
    by_cases hK : Ψ (pictureChart P θ i z) ∈ ψ '' crossBox
    · obtain ⟨p, hp, e⟩ := hK
      rw [← hpic hz] at e
      have hpz : p = flatPt z := levelMap_injective hθ (hEi i) ((hbox1 hp).trans (by norm_num))
        (abs_le.2 hz.2) (hΨi ((hlev (hbox1 hp)).trans e))
      subst hpz
      have hz' : z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2) := by
        obtain ⟨h1, h2⟩ := abs_le.1 (hp 1)
        exact ⟨hz.1, by change -20 ≤ z.2 at h1; linarith, by change z.2 ≤ 20 at h2; linarith⟩
      rw [← hpic hz, hlev (hbox1 hp), hup z hz']
      exact (hV.upright i z hz').symm
    · exact hoff _ hK
  let G : Space → TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier := fun c =>
    ⟨Ψ (levelMap θ (E i) c), V' (Ψ (levelMap θ (E i) c))⟩
  set κ := crossMap (strandPlace _ k 0) (strandPlace _ k' 0) with hκ
  -- the strands which cross
  obtain ⟨L, hL, hLs⟩ : ∃ L : FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier,
      IsSwept X L (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' Skein.arcSet (crossedStrip θ (E i) k k')) ∪
        g₂ '' t.2.2.1) ∧
      L.support = O ∪ G '' {c | c ∈ crossedLines k k' ∧ |c 1| ≤ 24} := by
    have hstrip : ∀ r, ∀ σ ∈ Ioo (0 : ℝ) 1, IsFieldAlong (Canon.collarModel 2)
        (fun q => Ψ (crossedStrip θ (E i) k k' r q)) σ V' := fun r σ hσ => by
      refine isFieldAlong_crossedStrand hθτ (hE i) hk hψp.2.1 hψd hbox hup
        (fun {f σ} hf hfi hv h21 ⟨r, hr⟩ => ?_) r hσ
      have h1 : (f (σ, 0)).1 ∈ Ioo (3 / 2 : ℝ) (9 / 2) := by
        obtain ⟨h1, h2⟩ := abs_lt.1 (abs_strandPlace_sub_lt r (t := 0) (by norm_num))
        constructor <;> linarith
      refine (hV.flat i h1 hv (.inr ?_) hf hfi).congr ?_
      · rcases lt_abs.1 h21 with h | h
        exacts [.inr ⟨⟨h.le, hv.2.le⟩, r, hr⟩, .inl ⟨⟨hv.1.le, by linarith⟩, r, hr⟩]
      · have hc : ContinuousAt (fun s : ℝ => f (s, 0)) σ := ContinuousAt.comp (g := f)
          hf.continuousAt (continuous_id.prodMk continuous_const).continuousAt
        filter_upwards [hc (prod_mem_nhds (isOpen_Ioo.mem_nhds h1) (isOpen_Ioo.mem_nhds hv))]
          with s hs
        exact hVV _ ⟨Ioo_subset_Icc_self hs.1, Ioo_subset_Icc_self hs.2⟩
    obtain ⟨L, h1, h2⟩ := hV.exists_link
      (isThroughSystem_crossedStrip hθ (hEs i) (hEi i) (hE i) hP hk)
      (K := stripMap (E i) '' crossBox) (V' := V')
      (isCompact_crossBox.image (FurtherNotions.PointAction.contMDiff_spotMap
        (hEs i).contMDiff |>.continuous.comp (continuous_const.add continuous_id)))
      (by rintro _ ⟨p, -, rfl⟩; exact hφI i p) (fun z hz => hoff z (by rwa [hψ, image_comp]))
      (fun j => j.elim0) hstrip
    have h0 : Skein.bandSet
        (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
    rw [h0, empty_union] at h1
    refine ⟨L, h1, h2.trans (congrArg _ (Subset.antisymm ?_ ?_))⟩
    · rintro _ ⟨_, ⟨_, ⟨j, _⟩ | ⟨r, s, hs, rfl⟩, rfl⟩, rfl⟩
      · exact j.elim0
      · refine ⟨spaceStrip (halfWidth (P.colour i)) (crossPlace k k' r) (crossHeight k' r) (s, 0),
          ⟨⟨r, ?_, rfl⟩, abs_le.2 (runLevel_mem hs)⟩, rfl⟩
        show _ - _ * (0 : ℝ) = _
        rw [mul_zero, sub_zero]
        rfl
    · rintro _ ⟨c, ⟨⟨r, h3, h4⟩, hc⟩, rfl⟩
      obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc zero_le_one
        contDiff_runLevel.continuous.continuousOn (show c 1 ∈ Icc (runLevel 0) (runLevel 1) by
          rw [runLevel_zero, runLevel_one]; exact abs_le.1 hc)
      refine ⟨_, ⟨_, .inr ⟨r, s, hs, rfl⟩, rfl⟩, ?_⟩
      have e : c = spaceStrip (halfWidth (P.colour i)) (crossPlace k k' r) (crossHeight k' r)
          (s, 0) := by
        ext j
        fin_cases j
        · simp [spaceStrip, hsc, h3]
        · exact hsc.symm
        · simp [spaceStrip, hsc, h4]
      rw [e]
      rfl
  -- flat pictures
  have hlink : ∀ {S₀ : Set (ℝ × ℝ)} {N M : ℕ} {b : Fin N → ℝ × ℝ → ℝ × ℝ}
      {a : Fin M → ℝ × ℝ → ℝ × ℝ}, IsFlatPicture (P.colour i) (P.colour i) S₀ b a →
      (∀ z ∈ S₀, |z.2| ≤ 43 / 2 ∨
        z ∈ strandLines (P.colour i) (Icc (-24) (-21)) ∪ strandLines (P.colour i) (Icc 21 24)) →
      ∃ L : FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier,
        IsSwept X L (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (pictureChart P θ i ''
          (Skein.bandSet b ∪ Skein.arcSet a))) ∪ g₂ '' t.2.2.1) ∧
        L.support = O ∪ G '' {c | c ∈ flatLines S₀ ∧ |c 1| ≤ 24} := by
    intro S₀ N M b a hS hS'
    have hwin : S₀ ⊆ pictureWindow := fun z hz => hS.subset_window (hS.core_subset hz)
    obtain ⟨L, h1, h2⟩ := hV.exists_pictureLink (fun _ => hθ) hj hg (N := fun _ => N)
      (M := fun _ => M) (b := fun _ => b) (a := fun _ => a) (S₀ := fun _ => S₀)
      (fun l => by rw [hP l]; exact hS) (fun l => by rw [hP l]; exact hS')
      (b₀ := fun j : Fin 0 => j.elim0) (W₀ := fun _ => 0)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun j => j.elim0) (fun j => j.elim0) fun l => disjoint_left.2 fun x ⟨j, _⟩ => j.elim0
    have h0 : Skein.bandSet
        (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
    have h0' : Canon.Skein.BoxAlgebra.coreSet
        (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
    rw [h0, empty_union, iUnion_of_forall_eq hP] at h1
    rw [h0', image_empty, image_empty, union_empty, iUnion_of_forall_eq hP] at h2
    refine ⟨L, h1, h2.trans (congrArg _ (Subset.antisymm ?_ ?_))⟩
    · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      refine ⟨flatPt z, ⟨⟨rfl, hz⟩, abs_le.2 (hwin hz).2⟩, ?_⟩
      show (⟨_, V' (Ψ (levelMap θ (E i) (flatPt z)))⟩ : TangentBundle _ _) = _
      rw [hpic (hwin hz), hVV z (hwin hz)]
    · rintro _ ⟨c, ⟨⟨h2, hz⟩, -⟩, rfl⟩
      have hc : c = flatPt (c 0, c 1) := by
        ext j
        fin_cases j
        exacts [rfl, rfl, h2]
      refine ⟨_, ⟨_, ⟨_, hz, rfl⟩, rfl⟩, ?_⟩
      show _ = (⟨_, V' (Ψ (levelMap θ (E i) c))⟩ : TangentBundle _ _)
      rw [hc, hpic (hwin hz), hVV _ (hwin hz)]
      rfl
  -- the crossing
  have hκl : ∀ p ∈ modelBox, κ p ∈ crossBox := fun p hp j => by
    obtain ⟨a1, a2⟩ := abs_lt.1 (hp 0)
    obtain ⟨b1, b2⟩ := abs_lt.1 (hp 1)
    fin_cases j
    exacts [abs_armPlace_le hk _, abs_le.2 ⟨by show -20 ≤ 7 / 2 + (p 0 + p 1); linarith,
      by show 7 / 2 + (p 0 + p 1) ≤ 20; linarith⟩, (hp 2).le.trans (by norm_num)]
  have hκG : ∀ p ∈ modelBox, G (κ p) =
      tangentMap (𝓡 3) (Canon.collarModel 2) (ψ ∘ κ) ⟨p, vertical⟩ := fun p hp => by
    refine Bundle.TotalSpace.ext (hlev (hbox1 (hκl p hp))) (heq_of_eq ?_)
    show V' (Ψ (levelMap θ (E i) (κ p))) = mfderiv (𝓡 3) (Canon.collarModel 2) (ψ ∘ κ) p vertical
    rw [hlev (hbox1 (hκl p hp)), hbox _ (hκl p hp),
      mfderiv_comp p (hψp.2.1.mdifferentiableAt (by simp))
        (contDiff_crossMap.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv]
    exact (congrArg (mfderiv (𝓡 3) (Canon.collarModel 2) ψ (κ p))
      (fderiv_crossMap_vertical p)).symm
  have hinj : ∀ c c', |c 1| ≤ 24 → |c' 1| ≤ 24 → (G c).proj = (G c').proj → c = c' :=
    fun c c' hc hc' h => levelMap_injective hθ (hEi i) hc hc' (hΨi h)
  have hO : ∀ z ∈ O, ∀ p ∈ modelBox, z.proj ≠ (ψ ∘ κ) p := fun z hz p _ =>
    hV.outside _ ⟨z, hz, rfl⟩ _ (hφI i _)
  have hedge : ∀ {z : ℝ × ℝ}, z.2 ∈ Icc (-24 : ℝ) 24 →
      (43 / 2 < |z.2| → ∃ r, z.1 = strandPlace (P.colour i) r 0) →
      |z.2| ≤ 43 / 2 ∨ z ∈ strandLines (P.colour i) (Icc (-24) (-21)) ∪
        strandLines (P.colour i) (Icc 21 24) := fun {z} hz h => by
    refine (le_or_gt |z.2| (43 / 2)).imp_right fun hlt => ?_
    obtain ⟨r, hr⟩ := h hlt
    rcases lt_abs.1 hlt with h' | h'
    exacts [.inr ⟨⟨by linarith, hz.2⟩, r, hr⟩, .inl ⟨⟨hz.1, by linarith⟩, r, hr⟩]
  obtain ⟨_, _, b₀, a₀, hst, hstr⟩ := exists_straightPicture (P.colour i)
  obtain ⟨LA, hA, hAs⟩ := hlink hst fun z hz => hedge hz.1 fun _ => hz.2
  obtain ⟨LB, hB, hBs⟩ := hlink hT fun z hz => hedge hz.1 fun hlt => by
    refine (((isCrossPiece_turnback hk).outside (flatPt z) ?_ (abs_le.2 hz.1)).1 ⟨rfl, hz⟩).2
    rintro ⟨p, hp, e⟩
    have := hκl p hp 1
    rw [hκ, e] at this
    exact absurd (this.trans (by norm_num)) hlt.not_ge
  have hpos : IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
      (ψ ∘ κ) := isPositiveEmbedding_change hψp (by
    rw [← Manifold.Orientation.toOther_euclidean]
    exact isPositiveEmbedding_iff.2 ⟨contDiff_crossMap.contMDiff,
      injective_crossMap (strandPlace_lt hk), preserves_crossMap (strandPlace_lt hk)⟩)
  refine ⟨L, LA, LB, ⟨ψ ∘ κ, O ∪ G '' restLines k k', hpos,
    (isCrossPiece_crossed hk).agreesWith hκG hinj hO hLs,
    (isCrossPiece_straight hk).agreesWith hκG hinj hO hAs,
    (isCrossPiece_turnback hk).agreesWith hκG hinj hO hBs⟩, hL, ?_, hB⟩
  rwa [← iUnion_straightPictures P fun _ => hθ, iUnion_of_forall_eq hP, ← hstr]

end FurtherTheorems.GraphLikeBasis
