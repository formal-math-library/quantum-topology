/-
Readings carried along the moves of nodes which keep the level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Relevel
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Joined
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Steps
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Readings along moves which keep the level

A diagram read on a node is, up to an isotopy, read off tubes in a surgery of space on its dots.
So a move of nodes which keeps the level and, seen in this surgery in general position, relates
the diagrams read, carries a reading to a reading related to it by moves.  Slides and changes of
the parameters of the tubes are of this kind.

## Main results

* `HandleCalculus.isReading_spatialDiagram`: the diagram read off tubes is a reading.
* `HandleCalculus.IsReading.exists_of_level`: the same lower side and level.
* `HandleCalculus.IsReading.exists_of_isSlide`: slides.
* `HandleCalculus.IsReading.exists_of_isReparam`: changes of parameters.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)
open HandleCalculus.Cerf (IsTubes)
open HandleCalculus.Calculus (AreTubeJoined isTubes_comp_diffeomorph exists_isotopic_isReadable
  areReadRelated_comp_of_isotopic)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 4) M} {N N' : Cerf.Node M}
  {D : KirbyDiagram} {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}

omit [T2Space M] in
/-- **The diagram read off the tubes of a node** in a surgery of space on a link of linking
matrix zero is a reading of the node. -/
theorem isReading_spatialDiagram (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (hF : F.linkingMatrix = 0)
    {j : Y.carrier → M} (hj : IsLevelCopy N o Y j) {T : Fin N.count → ℝ × ℂ → Y.carrier}
    (hT : IsTubes T) (hjT : (fun i p => j (T i p)) = N.tube) (hr : IsReadable F ψ T)
    (hd : IsDottable (readPair g hr) (pairDots (isApart_readLink g hr))) :
    IsReading N o (spatialDiagram (readPair g hr) (pairDots (isApart_readLink g hr)) hd) :=
  isReading_pairDiagram (T := coreBand T) (e := Equiv.refl (Fin N.count)) hj
    (fun i t => by rw [tangentMap_coreBand hT hj.1, nodeBand, ← hjT])
    ⟨disjoint_left.2 fun x hx hx' => by
      rw [image_toFramedLink] at hx hx'
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact (spaceLift_mem (hr.mem i _)).1 hx',
      τ, ψ, σ, hτ, g, fun i t => tangentMap_readLink g hr i t⟩ hF (isApart_readLink g hr) hd.2

omit [T2Space M] in
/-- A diagram read on a node is read, up to isotopy, off readable tubes in a surgery of space. -/
theorem IsReading.exists_readable (hD : IsReading N o D) (hN : N.IsRegular) :
    ∃ (Y : ClosedOrientedManifold 3) (j : Y.carrier → M) (F : SpatialFramedLink)
      (τ : Fin F.numComponents → ℝ × ℂ → E3) (ψ : SphereThree → Y.carrier)
      (σ : Fin F.numComponents → ℝ × ℂ → Y.carrier)
      (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
      (T : Fin N.count → ℝ × ℂ → Y.carrier) (hr : IsReadable F ψ T)
      (hd : IsDottable (readPair g hr) (pairDots (isApart_readLink g hr))),
      IsLevelCopy N o Y j ∧ F.toLink.HasTubeFramings τ F.framingNumber ∧ F.linkingMatrix = 0 ∧
        IsTubes T ∧ (fun i p => j (T i p)) = N.tube ∧
        D.MoveEquivalent
          (spatialDiagram (readPair g hr) (pairDots (isApart_readLink g hr)) hd) := by
  obtain ⟨Y, j, T₀, F, G, e, hFG, b, q, hj, hT₀, ⟨hdis, τ, ψ, σ, hτ, g, hG⟩, hF, hm, hdot⟩ := hD
  obtain ⟨hdp, hiso⟩ :=
    exists_isIsotopic_pairDiagram hFG (framingNumber_eq_zero_of_linkingMatrix hF) hm hdot
  obtain ⟨T, hT, hjT⟩ := hj.exists_tubeLift hN
  have hband : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (G.toFramedLink.band (e i) t) =
      coreBand T i t := fun i t => (hG i t).trans (hj.band_eq hT hjT (hT₀ i t))
  have hr : IsReadable F ψ T := ⟨hT.isCores, fun i s =>
    ⟨G.curve (e i) (s / (2 * π)), fun hm' => by
      obtain ⟨a, u, he⟩ := mem_iUnion.1 hm'
      exact hFG a (e i) u _ he,
      (congrArg Bundle.TotalSpace.proj (hband i (s / (2 * π)))).trans (by
        show T i (2 * π * (s / (2 * π)), 0) = _
        rw [mul_div_cancel₀ s two_pi_pos.ne'])⟩⟩
  have hread := readLink_eq_of_band g hr e hdis hband
  let p : Fin (F.numComponents + G.numComponents) ≃ Fin (F.numComponents + N.count) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) e.symm).trans finSumFinEquiv)
  have hpl : ∀ a, p (Fin.castAdd _ a) = Fin.castAdd _ a := fun a => by simp [p]
  have hpr : ∀ a, p (Fin.natAdd _ a) = Fin.natAdd _ (e.symm a) := fun a => by simp [p]
  have hrel : AreMoveRelated (F.join G hFG) (pairDots hFG) (readPair g hr)
      (pairDots (isApart_readLink g hr)) := by
    refine areMoveRelated_of_isIsotopicVia (e := p)
      (isIsotopicVia_of_curve_eq (U := F.join G hFG) (U' := readPair g hr) p
        (fun l => ?_) fun l => ?_) fun k => ?_
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) l
      · exact ((congrArg (readPair g hr).curve (hpl a)).trans
          (SpatialFramedLink.join_curve_left (isApart_readLink g hr) a)).trans
          (SpatialFramedLink.join_curve_left hFG a).symm
      · refine ((congrArg (readPair g hr).curve (hpr a)).trans
          (SpatialFramedLink.join_curve_right (isApart_readLink g hr) (e.symm a))).trans ?_
        rw [← (hread (e.symm a)).1, e.apply_symm_apply]
        exact (SpatialFramedLink.join_curve_right hFG a).symm
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) l
      · exact ((congrArg (readPair g hr).framing (hpl a)).trans
          (SpatialFramedLink.join_framing_left (isApart_readLink g hr) a)).trans
          (SpatialFramedLink.join_framing_left hFG a).symm
      · refine ((congrArg (readPair g hr).framing (hpr a)).trans
          (SpatialFramedLink.join_framing_right (isApart_readLink g hr) (e.symm a))).trans ?_
        rw [← (hread (e.symm a)).2, e.apply_symm_apply]
        exact (SpatialFramedLink.join_framing_right hFG a).symm
    · obtain ⟨l, rfl⟩ := p.surjective k
      refine Iff.trans ?_ (iff_of_eq (congrArg (· ∈ pairDots hFG) (p.symm_apply_apply l).symm))
      induction l using Fin.addCases with
      | left a => rw [hpl]; exact iff_of_true a.isLt a.isLt
      | right a =>
        rw [hpr]
        exact iff_of_false (fun hm => absurd hm (Nat.not_lt.2 (Nat.le_add_right _ _)))
          (fun hm => absurd hm (Nat.not_lt.2 (Nat.le_add_right _ _)))
  have hdot₀ : IsDottable (F.join G hFG) (pairDots hFG) :=
    ⟨(pairDiagram hFG (framingNumber_eq_zero_of_linkingMatrix hF) hdp).framing_dotted, hdp⟩
  exact ⟨Y, j, F, τ, ψ, σ, g, T, hr, hrel.1.1 hdot₀, hj, hτ, hF, hT, hjT,
    .trans _ _ _ (.rel _ _ (Or.inl hiso)) (hrel.2 hdot₀ _)⟩

omit [T2Space M] in
/-- Whether the surgery link may carry the dots does not depend on the tubes read. -/
theorem isDottable_readPair {m m' : ℕ} (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {S : Fin m → ℝ × ℂ → Y.carrier} {S' : Fin m' → ℝ × ℂ → Y.carrier} {hr : IsReadable F ψ S}
    (hd : IsDottable (readPair g hr) (pairDots (isApart_readLink g hr)))
    (hr' : IsReadable F ψ S') :
    IsDottable (readPair g hr') (pairDots (isApart_readLink g hr')) := by
  obtain ⟨h0, Δ, hΔ, hdis⟩ := hd
  let Δ' : Fin (F.numComponents + m') → ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Fin.append (fun a => Δ (Fin.castAdd _ a)) fun _ _ => toSphereThree 0
  have hval : ∀ a, Δ' (Fin.castAdd m' a) = Δ (Fin.castAdd _ a) := fun a => Fin.append_left _ _ a
  have hmem : ∀ k ∈ pairDots (isApart_readLink g hr'),
      ∃ a : Fin F.numComponents, k = Fin.castAdd m' a := fun k hk => ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
  refine ⟨fun k hk => ?_, Δ', fun k hk => ?_, fun k hk l hl hkl => ?_⟩
  · obtain ⟨a, rfl⟩ := hmem k hk
    exact (SpatialFramedLink.framingNumber_join_left (isApart_readLink g hr') a).trans
      ((SpatialFramedLink.framingNumber_join_left (isApart_readLink g hr) a).symm.trans
        (h0 _ a.isLt))
  · obtain ⟨a, rfl⟩ := hmem k hk
    obtain ⟨h1, h2, h3, h4⟩ := hΔ (Fin.castAdd _ a) a.isLt
    rw [hval]
    refine ⟨h1, h2, h3, fun t => (h4 t).trans ?_⟩
    show Knot.stereoInv ((readPair g hr).curve (Fin.castAdd _ a) _) =
      Knot.stereoInv ((readPair g hr').curve (Fin.castAdd _ a) _)
    exact congrArg Knot.stereoInv ((congrFun
      (SpatialFramedLink.join_curve_left (isApart_readLink g hr) a) _).trans
      (congrFun (SpatialFramedLink.join_curve_left (isApart_readLink g hr') a) _).symm)
  · obtain ⟨a, rfl⟩ := hmem k hk
    obtain ⟨a', rfl⟩ := hmem l hl
    rw [hval, hval]
    exact hdis _ a.isLt _ a'.isLt fun e => hkl (congrArg _ (Fin.castAdd_injective _ _ e))

/-- **Nodes with one level are read together**, and a move between them carries a reading to one
related to it by moves if, in every surgery in general position, it relates the diagrams read. -/
theorem IsReading.exists_of_level (hD : IsReading N o D) (hN : N.IsRegular) (hN' : N'.IsRegular)
    (hlow : N'.low = N.low) (hlev : N'.level = N.level) :
    ∃ D', IsReading N' o D' ∧
      ((∀ (Y : ClosedOrientedManifold 3) (j : Y.carrier → M), IsLevelCopy N o Y j →
        ∀ (F : SpatialFramedLink) (τ : Fin F.numComponents → ℝ × ℂ → E3)
          (ψ : SphereThree → Y.carrier) (σ : Fin F.numComponents → ℝ × ℂ → Y.carrier)
          (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ),
          F.toLink.HasTubeFramings τ F.framingNumber →
          ∀ (S : Fin N.count → ℝ × ℂ → Y.carrier) (S' : Fin N'.count → ℝ × ℂ → Y.carrier),
            IsTubes S → IsTubes S' → (fun i p => j (S i p)) = N.tube →
            (fun i p => j (S' i p)) = N'.tube →
            ∀ (hr : IsReadable F ψ S) (hr' : IsReadable F ψ S'),
            AreMoveRelated (readPair g hr) (pairDots (isApart_readLink g hr)) (readPair g hr')
              (pairDots (isApart_readLink g hr'))) →
        D.MoveEquivalent D') := by
  obtain ⟨Y, j, F, τ, ψ, σ, g, T, hr, hd, hj, hτ, hF, hT, hjT, hDT⟩ := hD.exists_readable hN
  obtain ⟨T', hT', hjT'⟩ := (hj.of_low_eq hN hN' hlow hlev).exists_tubeLift hN'
  obtain ⟨h, hh, hread⟩ := exists_isotopic_isReadable g isOpen_univ (ι := Bool)
    (m := fun b => bif b then N.count else N'.count)
    (fun _ => Diffeomorph.refl (𝓡 3) Y.carrier ∞)
    (T := fun b => match b with
      | true => T
      | false => T')
    (fun b => match b with
      | true => hT
      | false => hT')
    fun _ _ _ _ _ => mem_univ _
  have hr₁ : IsReadable F ψ fun i => h ∘ T i := hread true
  have hr₂ : IsReadable F ψ fun i => h ∘ T' i := hread false
  have h₁ : AreReadRelated g T fun i => h ∘ T i :=
    areReadRelated_comp_of_isotopic g hτ hh hT (Diffeomorph.refl (𝓡 3) Y.carrier ∞)
  have hj₁ : IsLevelCopy N o Y (j ∘ h.symm) := hj.comp_symm h
    ((Manifold.Orientation.preserves_ofOther_iff Y.orientation Y.orientation h).2
      (hh.isOrientationPreserving _))
  have e₁ : (fun i p => (j ∘ h.symm) (h (T i p))) = N.tube :=
    (funext fun i => funext fun p => congrArg j (h.symm_apply_apply (T i p))).trans hjT
  have e₂ : (fun i p => (j ∘ h.symm) (h (T' i p))) = N'.tube :=
    (funext fun i => funext fun p => congrArg j (h.symm_apply_apply (T' i p))).trans hjT'
  refine ⟨_, isReading_spatialDiagram g hτ hF (hj₁.of_low_eq hN hN' hlow hlev)
    (isTubes_comp_diffeomorph hT' h) e₂ hr₂ (isDottable_readPair g hd hr₂), fun hmove => ?_⟩
  have h₂ := hmove Y (j ∘ h.symm) hj₁ F τ ψ σ g hτ _ _ (isTubes_comp_diffeomorph hT h)
    (isTubes_comp_diffeomorph hT' h) e₁ e₂ hr₁ hr₂
  exact .trans _ _ _ hDT (.trans _ _ _ ((h₁ hr hr₁).2 hd ((h₁ hr hr₁).1.1 hd)) (h₂.2 _ _))

/-- **A slide carries readings.** -/
theorem IsReading.exists_of_isSlide (hD : IsReading N o D) (hN : N.IsRegular)
    (hN' : N'.IsRegular) (h : N.IsSlide N') :
    ∃ D', IsReading N' o D' ∧ D.MoveEquivalent D' :=
  let ⟨D', hD', hrel⟩ := hD.exists_of_level hN hN' h.1 h.2.1
  ⟨D', hD', hrel fun _ _ hj _ _ _ _ g hτ _ _ hS hS' eS eS' hr hr' =>
    hj.areMoveRelated_of_step g hτ hN hN rfl (Or.inr h) hS hS' eS eS'
      (Diffeomorph.refl (𝓡 3) _ ∞) hr hr'⟩

variable {m : ℕ}

/-- The framed core of a tube with the parameter of its circle reflected and the normal
coordinate changed by a linear map fixing the framing direction. -/
theorem coreBand_reflect {S : Fin m → ℝ × ℂ → Y.carrier} (hS : IsTubes S) (ε : Fin m → ℝ)
    (L : Fin m → ℂ →L[ℝ] ℂ) (hL : ∀ i, L i 1 = 1) (i : Fin m) (t : ℝ) :
    coreBand (fun i p => S i (ε i * p.1, L i p.2)) i t = coreBand S i (ε i * t) := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ε i • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((L i).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hA : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) A
      (2 * π * t, (0 : ℂ)) A := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact A.hasFDerivAt.hasMFDerivAt
  have h := ((hS.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (2 * π * t, (0 : ℂ)) hA
  have e : A (2 * π * t, 0) = (2 * π * (ε i * t), 0) := by
    simp [A]; ring
  simp only [coreBand]
  rw [show (fun p : ℝ × ℂ => S i (ε i * p.1, L i p.2)) = S i ∘ A from funext fun p => rfl,
    h.mfderiv,
    show ((ε i * (2 * π * t), L i (0 : ℂ)) : ℝ × ℂ) = A (2 * π * t, 0) from by simp [A], e]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) _ (A (0, 1)) = _
  rw [show A (0, 1) = ((0 : ℝ), (1 : ℂ)) by simp [A, hL]]

/-- **Reflections of the parameters** keep the diagram read up to isotopy. -/
theorem areReadRelated_reflect (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {S : Fin m → ℝ × ℂ → Y.carrier} (hS : IsTubes S) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (L : Fin m → ℂ →L[ℝ] ℂ) (hL : ∀ i, L i 1 = 1) :
    AreReadRelated g S fun i p => S i (ε i * p.1, L i p.2) := fun h h' => by
  classical
  let r : Fin m → Bool := fun i => decide (ε i = -1)
  let R : Fin (F.numComponents + m) → Bool := Fin.append (fun _ => false) r
  have hdis : Disjoint ((readLink g h).reverseComponents r).toFramedLink.image
      F.toFramedLink.image := disjoint_left.2 fun x hx hx' => by
    rw [image_toFramedLink] at hx hx'
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    have hoff : ∀ u, (readLink g h).curve i u ∉ F.toLink.image := fun u =>
      (spaceLift_mem (h.mem i _)).1
    refine absurd hx' ?_
    show (if r i then (readLink g h).curve i (-t) else (readLink g h).curve i t) ∉ F.toLink.image
    split <;> exact hoff _
  have hband : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      (((readLink g h).reverseComponents r).toFramedLink.band i t) =
        coreBand (fun i p => S i (ε i * p.1, L i p.2)) i t := fun i t => by
    refine (congrArg (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)) ?_).trans
      ((tangentMap_readLink g h i (ε i * t)).trans (coreBand_reflect hS ε L hL i t).symm)
    show (⟨(if r i then (readLink g h).curve i (-t) else (readLink g h).curve i t),
      (if r i then (readLink g h).framing i (-t) else (readLink g h).framing i t)⟩ :
        TangentBundle (𝓡 3) E3) =
      ⟨(readLink g h).curve i (ε i * t), (readLink g h).framing i (ε i * t)⟩
    rcases hε i with e | e
    · have : r i = false := by simp [r, e]; norm_num
      rw [this, e, one_mul]
      rfl
    · have : r i = true := by simp [r, e]
      rw [this, e, neg_one_mul]
      rfl
  have key := readLink_eq_of_band g h' (G := (readLink g h).reverseComponents r) (Equiv.refl _)
    hdis hband
  refine (areMoveRelated_reverseComponents (readPair g h) R _).trans
    (areMoveRelated_of_isIsotopicVia (e := Equiv.refl (Fin (F.numComponents + m)))
      (isIsotopicVia_of_curve_eq (U := (readPair g h).reverseComponents R)
        (U' := readPair g h') (Equiv.refl _) (fun l => ?_) fun l => ?_) fun _ => Iff.rfl)
  · change Fin (F.numComponents + m) at l
    funext t
    induction l using Fin.addCases with
    | left a =>
      show (readPair g h').curve (Fin.castAdd _ a) t =
        if R (Fin.castAdd _ a) then _ else (readPair g h).curve (Fin.castAdd _ a) t
      rw [show R (Fin.castAdd m a) = false from Fin.append_left _ _ a, if_neg Bool.false_ne_true]
      exact (congrFun (SpatialFramedLink.join_curve_left (isApart_readLink g h') a) t).trans
        (congrFun (SpatialFramedLink.join_curve_left (isApart_readLink g h) a) t).symm
    | right i =>
      show (readPair g h').curve (Fin.natAdd _ i) t =
        if R (Fin.natAdd _ i) then (readPair g h).curve (Fin.natAdd _ i) (-t)
          else (readPair g h).curve (Fin.natAdd _ i) t
      rw [show R (Fin.natAdd F.numComponents i) = r i from Fin.append_right _ _ i]
      refine (congrFun ((SpatialFramedLink.join_curve_right (isApart_readLink g h') i).trans
        (key i).1.symm) t).trans ?_
      show (if r i then (readLink g h).curve i (-t) else (readLink g h).curve i t) = _
      split <;>
        exact (congrFun (SpatialFramedLink.join_curve_right (isApart_readLink g h) i) _).symm
  · change Fin (F.numComponents + m) at l
    funext t
    induction l using Fin.addCases with
    | left a =>
      show (readPair g h').framing (Fin.castAdd _ a) t =
        if R (Fin.castAdd _ a) then _ else (readPair g h).framing (Fin.castAdd _ a) t
      rw [show R (Fin.castAdd m a) = false from Fin.append_left _ _ a, if_neg Bool.false_ne_true]
      exact (congrFun (SpatialFramedLink.join_framing_left (isApart_readLink g h') a) t).trans
        (congrFun (SpatialFramedLink.join_framing_left (isApart_readLink g h) a) t).symm
    | right i =>
      show (readPair g h').framing (Fin.natAdd _ i) t =
        if R (Fin.natAdd _ i) then (readPair g h).framing (Fin.natAdd _ i) (-t)
          else (readPair g h).framing (Fin.natAdd _ i) t
      rw [show R (Fin.natAdd F.numComponents i) = r i from Fin.append_right _ _ i]
      refine (congrFun ((SpatialFramedLink.join_framing_right (isApart_readLink g h') i).trans
        (key i).2.symm) t).trans ?_
      show (if r i then (readLink g h).framing i (-t) else (readLink g h).framing i t) = _
      split <;>
        exact (congrFun (SpatialFramedLink.join_framing_right (isApart_readLink g h) i) _).symm

/-- **A change of the parameters of the tubes carries readings.** -/
theorem IsReading.exists_of_isReparam (hD : IsReading N o D) (hN : N.IsRegular)
    (hN' : N'.IsRegular) (h : N.IsReparam N') :
    ∃ D', IsReading N' o D' ∧ D.MoveEquivalent D' := by
  obtain ⟨hlow, hlev, e, he⟩ := h
  choose a ε l hε hl htube using he
  obtain ⟨D', hD', hrel⟩ := hD.exists_of_level hN hN' hlow hlev
  refine ⟨D', hD', hrel ?_⟩
  intro Y j hj F τ ψ σ g hτ S S' hS hS' eS eS' hr hr'
  have hL : ∀ i, ∃ L : ℂ →L[ℝ] ℂ, (L : ℂ → ℂ) = l i ∧ L 1 = 1 := fun i => by
    rcases hl i with h | h
    · exact ⟨ContinuousLinearMap.id ℝ ℂ, h.symm, rfl⟩
    · exact ⟨Complex.conjCLE, h ▸ rfl, map_one (starRingEnd ℂ)⟩
  choose L hLl hL1 using hL
  set S₁ : Fin N.count → ℝ × ℂ → Y.carrier := fun i p => S i (a i + p.1, p.2)
  have eS' : ∀ i p, S' (e i) p = S₁ i (ε i * p.1, L i p.2) := fun i p => hj.2.1.injective (by
    rw [show S₁ i (ε i * p.1, L i p.2) = S i (a i + ε i * p.1, L i p.2) from rfl,
      congrFun (congrFun eS i), congrFun (congrFun eS' (e i)), hLl]
    exact htube i p.1 p.2)
  have hsh : ∀ b : Fin N.count → ℝ, IsTubes fun i p => S i (b i + p.1, p.2) := fun b => by
    refine ⟨fun i => (hS.contMDiff i).comp ((contMDiff_const.add contMDiff_fst).prodMk
        contMDiff_snd), fun i t w => ?_, fun i p => ?_, fun i k s t w w' eq => ?_⟩
    · show S i (b i + (t + 2 * π), w) = S i (b i + t, w)
      rw [← add_assoc, hS.periodic]
    · have hsh : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
          (fun p : ℝ × ℂ => (b i + p.1, p.2)) p (ContinuousLinearMap.id ℝ (ℝ × ℂ)) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact ((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_add (b i)).prodMk
          hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)).hasMFDerivAt
      rw [show (fun p : ℝ × ℂ => S i (b i + p.1, p.2)) = S i ∘ fun p => (b i + p.1, p.2) from rfl,
        (((hS.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hsh).mfderiv]
      exact hS.mfderiv_bijective i (b i + p.1, p.2)
    · obtain ⟨rfl, hw, n, hn⟩ := hS.injective i k _ _ w w' eq
      exact ⟨rfl, hw, n, by linarith⟩
  have hjoin : AreTubeJoined S S₁ := by
    refine ⟨fun u i p => S i (u * a i + p.1, p.2), fun i => (hS.contMDiff i).comp
        (((contMDiff_fst.mul contMDiff_const).add (contMDiff_fst.comp contMDiff_snd)).prodMk
          (contMDiff_snd.comp contMDiff_snd)), fun u => hsh fun i => u * a i, ?_, ?_⟩
    · funext i p
      simp
    · funext i p
      simp [S₁]
  have hr₁ : IsReadable F ψ S₁ :=
    ⟨(hsh a).isCores, fun i s => hr.mem i (a i + s)⟩
  have hr₂ : IsReadable F ψ fun i => S' (e i) := hr'.comp_equiv e
  have hrefl := areReadRelated_reflect g (hsh a) hε L hL1
  have heq : (fun i => S' (e i)) = fun i p => S₁ i (ε i * p.1, L i p.2) :=
    funext fun i => funext (eS' i)
  exact ((hjoin.areReadRelated g hτ hr hr₁).trans
    ((heq ▸ hrefl) hr₁ hr₂)).trans
    (areMoveRelated_readPair_renumber g (T' := S') e hr₂ hr')

end HandleCalculus

end
