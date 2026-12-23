/-
The tubes of a node over a split model of its diagram.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.CoreBand
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Germs
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideModel
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Transport
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Tubes
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Reading

/-!
# Levels over split models

When a diagram is read on a node and some model in space of an isotopic diagram is split into the
dotted circles and the framed ones, every surgery on the dotted part is a copy of the level in
which all tubes along the framed part with the same framing numbers give the handles of the node.

## Main results

* `HandleCalculus.IsLevelCopy.comp_symm`: copies of the level under diffeomorphisms.
* `HandleCalculus.IsReading.exists_relevel`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A diffeomorphism carries tubes to tubes. -/
theorem isTubes_diffeomorph {Y Y' : ClosedOrientedManifold 3} {m : ℕ}
    {S : Fin m → ℝ × ℂ → Y.carrier} (hS : Cerf.IsTubes S)
    (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier) : Cerf.IsTubes fun i p => f (S i p) where
  contMDiff i := f.contMDiff.comp (hS.contMDiff i)
  periodic i t w := congrArg f (hS.periodic i t w)
  mfderiv_bijective i p := by
    rw [show (fun q => f (S i q)) = f ∘ S i from rfl, mfderiv_comp p
      (f.contMDiff.mdifferentiableAt (by simp)) ((hS.contMDiff i).mdifferentiableAt (by simp))]
    exact ((f.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (hS.mfderiv_bijective i p)
  injective i l s t w w' e := hS.injective i l s t w w' (f.injective e)

/-- The framed cores of tubes with reflected parameters. -/
private theorem coreBand_reparam {Y : ClosedOrientedManifold 3} {m : ℕ}
    {S : Fin m → ℝ × ℂ → Y.carrier} (hS : Cerf.IsTubes S) (ε : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    coreBand (fun i p => S i (ε i * p.1, p.2)) i t = coreBand S i (ε i * t) := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ε i • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hA : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) A
      (2 * Real.pi * t, (0 : ℂ)) A := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact A.hasFDerivAt.hasMFDerivAt
  have h := ((hS.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (2 * Real.pi * t, (0 : ℂ)) hA
  have e : A (2 * Real.pi * t, 0) = (2 * Real.pi * (ε i * t), 0) := by
    simp [A]; ring
  simp only [coreBand]
  rw [show (fun p : ℝ × ℂ => S i (ε i * p.1, p.2)) = S i ∘ A from funext fun p => rfl, h.mfderiv,
    show ((ε i * (2 * Real.pi * t), (0 : ℂ)) : ℝ × ℂ) = A (2 * Real.pi * t, 0) from by simp [A], e]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) _ (A (0, 1)) = _
  rw [show A (0, 1) = ((0 : ℝ), (1 : ℂ)) by simp [A]]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M} {N : Cerf.Node M}

/-- A copy of the level read through an orientation preserving diffeomorphism is one. -/
theorem IsLevelCopy.comp_symm {Y Y' : ClosedOrientedManifold 3} {j : Y.carrier → M}
    (hj : IsLevelCopy N o Y j) (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (hf : (Manifold.Orientation.ofOther Y.orientation).Preserves
      (Manifold.Orientation.ofOther Y'.orientation) f) :
    IsLevelCopy N o Y' (j ∘ f.symm) := by
  obtain ⟨hs, hemb, hran, hinj, hrk, hor⟩ := hj
  have hd : ∀ y', mfderiv (𝓡 3) (𝓡 4) (j ∘ f.symm) y' =
      (mfderiv (𝓡 3) (𝓡 4) j (f.symm y')).comp (mfderiv (𝓡 3) (𝓡 3) f.symm y') := fun y' =>
    mfderiv_comp y' (hs.mdifferentiableAt (by simp)) (f.symm.contMDiff.mdifferentiableAt (by simp))
  refine ⟨hs.comp f.symm.contMDiff, hemb.comp f.symm.toHomeomorph.isEmbedding,
    (Surjective.range_comp f.symm.surjective j).trans hran, fun y' => ?_, hrk,
    fun y' b c hc0 hcs => ?_⟩
  · rw [hd]
    exact (hinj _).comp
      ((f.symm.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective
  set y := f.symm y'
  have hy : f y = y' := f.apply_symm_apply y'
  obtain ⟨A, hA, hAo⟩ := hf y
  let A' : E3 ≃ₗ[ℝ] E3 := A
  have hinv : ∀ v : E3, (mfderiv (𝓡 3) (𝓡 3) f.symm y' (A' v) : E3) = v := fun v => by
    rw [show (A' v : E3) = mfderiv (𝓡 3) (𝓡 3) f y v from hA v, ← hy]
    have h := mfderiv_comp y (f.symm.contMDiff.mdifferentiableAt (by simp) (x := f y))
      (f.contMDiff.mdifferentiableAt (by simp))
    rw [show f.symm ∘ f = id from funext f.symm_apply_apply, mfderiv_id] at h
    exact (congrArg (fun T : E3 →L[ℝ] E3 => T v) h).symm
  let oy : _root_.Orientation ℝ E3 (Fin (Module.finrank ℝ E3)) :=
    (Manifold.Orientation.ofOther Y.orientation).toFun y
  let oy' : _root_.Orientation ℝ E3 (Fin (Module.finrank ℝ E3)) :=
    (Manifold.Orientation.ofOther Y'.orientation).toFun y'
  let b₁ : Module.Basis (Fin (Module.finrank ℝ E3)) ℝ E3 := b
  have hAo' : _root_.Orientation.map _ A' oy = oy' := by
    refine Eq.trans ?_ (hAo.trans ?_)
    · show _root_.Orientation.map _ A' oy = _root_.Orientation.reindex ℝ E3
        (finCongr (rfl : Module.finrank ℝ E3 = Module.finrank ℝ E3))
        (_root_.Orientation.map _ A' oy)
      simp
    · rw [hy]
  have key := hor y (b₁.map A'.symm) c hc0 fun i => (hcs i).trans <| by
    rw [hd]
    refine congrArg (mfderiv (𝓡 3) (𝓡 4) j y) ?_
    show (mfderiv (𝓡 3) (𝓡 3) f.symm y' (b₁ i) : E3) = A'.symm (b₁ i)
    conv_lhs => rw [← A'.apply_symm_apply (b₁ i)]
    exact hinv _
  refine Iff.trans ?_ key
  show b₁.orientation = oy' ↔ (b₁.map A'.symm).orientation = oy
  rw [← hAo', Module.Basis.orientation_map]
  exact ⟨fun e => by rw [e]; exact (_root_.Orientation.map _ A').symm_apply_apply oy,
    fun e => by rw [← e]; exact ((_root_.Orientation.map _ A').apply_symm_apply _).symm⟩

/-- Framed links with the same pieces, one of them joined after reversing, are isotopic alike. -/
private theorem isIsotopicVia_reverse_join {F G U : SpatialFramedLink} (h : F.IsApart G)
    (r : Fin (F.numComponents + G.numComponents) → Bool)
    (h' : (F.reverseComponents fun i => r (Fin.castAdd _ i)).IsApart
      (G.reverseComponents fun i => r (Fin.natAdd _ i)))
    {p : Fin (F.numComponents + G.numComponents) ≃ Fin U.numComponents}
    (hi : ((F.join G h).reverseComponents r).IsIsotopicVia U p) :
    ((F.reverseComponents fun i => r (Fin.castAdd _ i)).join
      (G.reverseComponents fun i => r (Fin.natAdd _ i)) h').IsIsotopicVia U p := by
  obtain ⟨ψ, g, H, K⟩ := hi
  have key : ∀ i : Fin (F.numComponents + G.numComponents),
      ((F.reverseComponents fun i => r (Fin.castAdd _ i)).join
        (G.reverseComponents fun i => r (Fin.natAdd _ i)) h').curve i =
          ((F.join G h).reverseComponents r).curve i ∧
      ((F.reverseComponents fun i => r (Fin.castAdd _ i)).join
        (G.reverseComponents fun i => r (Fin.natAdd _ i)) h').framing i =
          ((F.join G h).reverseComponents r).framing i := fun i => by
    induction i using Fin.addCases <;>
      simp [SpatialFramedLink.reverseComponents, Canon.Link.reverseComponents,
        SpatialFramedLink.join]
  refine ⟨ψ, g, fun i t => ?_, fun i => ?_⟩
  · rw [(key i).1]
    exact H i t
  · rw [(key i).1, (key i).2]
    exact K i

/-- **The handles of a node over a split model.** Every surgery on the dotted part of a model of
an isotopic diagram is a copy of the level, and tubes in it along the framed part with the same
framing numbers give the same handles as the tubes of the node. -/
theorem IsReading.exists_relevel (hN : N.IsRegular) {D D' : KirbyDiagram}
    (hD : IsReading N o D) (h : D.IsIsotopic D') {F' G' : SpatialFramedLink}
    (hFG' : F'.IsApart G') {q' : Fin D'.numComponents ≃ Fin (F'.join G' hFG').numComponents}
    (hm' : HasModel D'.link (F'.join G' hFG') q')
    (hdot' : ∀ i, i ∈ D'.dotted ↔ (q' i).val < F'.numComponents) {Y' : ClosedOrientedManifold 3}
    {τ' : Fin F'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → Y'.carrier}
    {σ' : Fin F'.numComponents → ℝ × ℂ → Y'.carrier}
    (hτ' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing Y'.orientation τ' ψ' σ') :
    ∃ (j' : Y'.carrier → M) (eN : Fin N.count ≃ Fin G'.numComponents),
      IsLevelCopy N o Y' j' ∧ ∀ (S : Fin N.count → ℝ × ℂ → Y'.carrier)
        (W : Fin G'.numComponents → ℝ → E3) (hW : ∀ l, Canon.IsFraming (G'.curve l) (W l)),
        Cerf.IsTubes S →
        (∀ l, (⟨G'.toLink, W, hW⟩ : SpatialFramedLink).framingNumber l = G'.framingNumber l) →
        (∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree)
          (⟨G'.curve (eN i) t, W (eN i) t⟩ : TangentBundle (𝓡 3) E3) = coreBand S i t) →
        HaveSameHandles N (N.withTube fun i p => j' (S i p)) := by
  obtain ⟨Y, j, T, F, G, e, hFG, b, q, hj, hT, ⟨-, τ, ψ, σ, hτ, g, hG⟩, -, hm, hdot⟩ := hD
  obtain ⟨b', hm'⟩ := hm'
  obtain ⟨π₀, ε, hiso, hfr, hdd⟩ := h
  let ε' : Fin D'.numComponents → Bool := fun k => xor (xor (ε k) (b (π₀ k))) (b' k)
  have hiso' : (((D.link.toLink.reorient b).sublink π₀.toEmbedding).reorient ε').IsotopicB
      (D'.link.toLink.reorient b') := by
    refine (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun k t => ?_)).trans (hiso.reorient b')
    simp only [Knot.Link.reorient_apply, Knot.Link.sublink_apply, Equiv.coe_toEmbedding, ε']
    cases ε k <;> cases b (π₀ k) <;> cases b' k <;> simp [Knot.Link.flip]
  have hK := ((hm.transport (L' := ⟨D'.link.toLink.reorient b', D'.link.framing⟩) π₀ ε' hiso'
    hfr).isIsotopicVia hm')
  set r : Fin (F.numComponents + G.numComponents) → Bool :=
    fun i => ε' (π₀.symm (q.symm i))
  set p : Fin (F.numComponents + G.numComponents) ≃ Fin (F'.numComponents + G'.numComponents) :=
    (π₀.trans q).symm.trans q'
  have hp : ∀ i, (p i).val < F'.numComponents ↔ i.val < F.numComponents := fun i => by
    have h1 := (hdot' (π₀.symm (q.symm i))).symm
    rw [hdd, π₀.apply_symm_apply, hdot] at h1
    exact h1.trans (iff_of_eq (congrArg (fun z : Fin (F.join G hFG).numComponents =>
      z.val < F.numComponents) (q.apply_symm_apply i)))
  have hapr : (F.reverseComponents fun i => r (Fin.castAdd _ i)).IsApart
      (G.reverseComponents fun i => r (Fin.natAdd _ i)) := fun a l s t e => by
    simp only [SpatialFramedLink.reverseComponents, Canon.Link.reverseComponents] at e
    split_ifs at e <;> exact hFG _ _ _ _ e
  obtain ⟨τr, σr, hτr, gr, -⟩ := g.exists_reverseComponents hτ fun i => r (Fin.castAdd _ i)
  set Fr := F.reverseComponents fun i => r (Fin.castAdd _ i)
  set Gr := G.reverseComponents fun i => r (Fin.natAdd _ i)
  have hτr' : Fr.toLink.HasTubeFramings τr Fr.framingNumber :=
    ⟨hτr.1, fun i => ⟨(hτr.2 i).1,
      (hτr.2 i).2.trans (F.framingNumber_reverseComponents _ i).symm⟩⟩
  obtain ⟨eG, f, V, hV, hf, hnum, hband⟩ := exists_diffeomorph_of_isIsotopicVia_join (F := Fr)
    (G := Gr) hapr hFG' (isIsotopicVia_reverse_join hFG r hapr hK) hp (τ := τr) (σ := σr)
    hτr' gr hτ' g'
  obtain ⟨S, hS, hjS⟩ := hj.exists_tubeLift hN
  let k : Fin N.count ≃ Fin G'.numComponents := e.trans eG
  refine ⟨j ∘ f.symm, k, hj.comp_symm f hf, fun S' W hW hS' hnum' hcore => ?_⟩
  let s : Fin N.count → ℝ := fun i => if r (Fin.natAdd _ (e i)) then -1 else 1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
    cases hr : r (Fin.natAdd _ (e i)) <;> simp [s, hr]
  let S₁ : Fin N.count → ℝ × ℂ → Y.carrier := fun i p => S i (s i * p.1, p.2)
  let S₂ : Fin N.count → ℝ × ℂ → Y.carrier := fun i p => f.symm (S' i p)
  have hS₁ := hj.haveSameHandles_reparam hN hS (fun _ => 0) hs (σ := fun _ => id) fun _ => .inl rfl
  simp only [zero_add, id_eq] at hS₁
  have hS₂ : Cerf.IsTubes S₂ := isTubes_diffeomorph hS' f.symm
  set χ : E3 → Y.carrier := f.symm ∘ ψ' ∘ toSphereThree
  let L : Canon.Link :=
    { numComponents := N.count
      curve := fun i => G'.curve (k i)
      smooth := fun i => G'.smooth _
      periodic := fun i => G'.periodic _
      deriv_ne_zero := fun i => G'.deriv_ne_zero _
      eq_imp := fun i l u v huv =>
        ⟨k.injective (G'.eq_imp _ _ u v huv).1, (G'.eq_imp _ _ u v huv).2⟩ }
  have hmem : ∀ l t, G'.curve l t ∈ F'.toLink.imageᶜ := fun l t hm => by
    obtain ⟨a, u, hu⟩ := mem_iUnion.1 hm
    exact hFG' a l u t hu
  have hχ : ∀ x ∈ F'.toLink.imageᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x := fun x hx =>
    (isLocalDiffeomorphAt_gluing g' hx).comp (K := 𝓡 3) (P := Y.carrier)
      (f.symm.isLocalDiffeomorph _)
  have hχinj : InjOn χ F'.toLink.imageᶜ := fun x hx y hy h =>
    injOn_gluing g' hx hy (f.symm.injective h)
  -- the framed cores of both systems, read in space
  have hread₁ : ∀ i t, tangentMap (𝓡 3) (𝓡 3) χ
      (⟨G'.curve (k i) t, V (k i) t⟩ : TangentBundle (𝓡 3) E3) = coreBand S₁ i t := fun i t => by
    have hb : tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨(G.reverseComponents fun i => r (Fin.natAdd _ i)).curve (e i) t,
          (G.reverseComponents fun i => r (Fin.natAdd _ i)).framing (e i) t⟩ :
            TangentBundle (𝓡 3) E3) = coreBand S i (s i * t) := by
      rw [← hj.band_eq hS hjS (hT i (s i * t)), ← hG]
      have hk : ((if r (Fin.natAdd _ (e i)) then G.curve (e i) (-t) else G.curve (e i) t) =
            G.curve (e i) (s i * t)) ∧
          (if r (Fin.natAdd _ (e i)) then G.framing (e i) (-t) else G.framing (e i) t) =
            G.framing (e i) (s i * t) := by
        cases hr : r (Fin.natAdd _ (e i)) <;> simp [s, hr]
      exact congrArg (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree))
        (Bundle.TotalSpace.ext hk.1 (heq_of_eq hk.2))
    have hd := (isLocalDiffeomorphAt_gluing g' (hmem (k i) t)).mdifferentiableAt (by simp)
    rw [show χ = f.symm ∘ (ψ' ∘ toSphereThree) from rfl, tangentMap_comp_at _
      (f.symm.contMDiff.mdifferentiableAt (by simp)) hd]
    have h2 := hband (e i) t
    rw [hb] at h2
    rw [show V (k i) t = V (eG (e i)) t from rfl, show G'.curve (k i) t = G'.curve (eG (e i)) t
      from rfl, ← h2, ← tangentMap_comp_at _ (f.symm.contMDiff.mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiableAt (by simp)), show f.symm ∘ f = id from
        funext f.symm_apply_apply, tangentMap_id]
    exact (coreBand_reparam hS s i t).symm
  have hread₂ : ∀ i t, tangentMap (𝓡 3) (𝓡 3) χ
      (⟨G'.curve (k i) t, W (k i) t⟩ : TangentBundle (𝓡 3) E3) = coreBand S₂ i t := fun i t => by
    have hd := (isLocalDiffeomorphAt_gluing g' (hmem (k i) t)).mdifferentiableAt (by simp)
    rw [show χ = f.symm ∘ (ψ' ∘ toSphereThree) from rfl, tangentMap_comp_at _
      (f.symm.contMDiff.mdifferentiableAt (by simp)) hd, hcore i t]
    exact tangentMap_coreBand hS' f.symm.contMDiff i t
  have hsplit : ∀ {Q : Fin N.count → ℝ × ℂ → Y.carrier} {W : Fin N.count → ℝ → E3},
      (∀ i t, tangentMap (𝓡 3) (𝓡 3) χ (⟨G'.curve (k i) t, W i t⟩ : TangentBundle (𝓡 3) E3) =
        coreBand Q i t) →
      (∀ i t, Q i (2 * Real.pi * t, 0) = χ (L.curve i t)) ∧ ∀ i t,
        (mfderiv (𝓡 3) (𝓡 3) χ (L.curve i t) (W i t) : E3) =
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Q i) (2 * Real.pi * t, 0) ((0 : ℝ), (1 : ℂ)) :=
    fun h => ⟨fun i t => (congrArg Bundle.TotalSpace.proj (h i t)).symm,
      fun i t => eq_of_heq (Bundle.TotalSpace.mk.inj (h i t)).2⟩
  have hfrn : ∀ (W : Fin G'.numComponents → ℝ → E3) (hW : ∀ l, Canon.IsFraming (G'.curve l) (W l))
      (i : Fin N.count),
      (⟨L, fun i => W (k i), fun i => hW _⟩ : SpatialFramedLink).framingNumber i =
        (⟨G'.toLink, W, hW⟩ : SpatialFramedLink).framingNumber (k i) := fun W hW i =>
    (SpatialFramedLink.framingNumber_eq_of_isotopy
      (F := ⟨L, fun i => W (k i), fun i => hW _⟩) (G := ⟨G'.toLink, W, hW⟩) k .refl
      (fun _ => .id) (fun _ _ => rfl) (fun i => by
        simpa [Canon.AmbientIsotopy.refl, Canon.CircleReparam.id] using (hW (k i)).homotopic_refl)
      i).symm
  obtain ⟨flip, hflip, hjoin⟩ := exists_isGermJoined_of_framingNumber_eq
    (τ₀ := fun a : Fin 0 => a.elim0) (L := L) F'.toLink.isCompact_image.isClosed.isOpen_compl
    hχ hχinj (fun i t => hmem (k i) t) (V := fun i => V (k i)) (V' := fun i => W (k i))
    (fun i => hV _) (fun i => hW _)
    (fun i => (hfrn V hV i).trans ((hnum _).trans
      ((hnum' _).symm.trans (hfrn W hW i).symm)))
    hS₁.1 hS₂ (hsplit hread₁).1 (hsplit hread₂).1 (hsplit hread₁).2 (hsplit hread₂).2
  have hS₂' := hj.haveSameHandles_reparam hN hS₂ (fun _ => 0) (ε := fun _ => 1)
    (fun _ => .inl rfl) hflip
  simp only [zero_add, one_mul] at hS₂'
  refine Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.trans _ _ _
    (hj.haveSameHandles_of_isGermJoined hN hS₁.1 hS₂'.1 hjoin) (hS₂'.2.symm _ _))
  have h0 := hS₁.2
  rwa [show (N.withTube fun i p => j (S i p)) = N by rw [hjS]; rfl] at h0

end HandleCalculus

end
