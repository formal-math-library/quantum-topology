/-
Two balls of a lasagna diagram that touch concentric spheres in caps on the two sides of a plane.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Carried
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.EmptyRow
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.Translation
import Canon.Lemmas.FurtherTheory.TreeChart.SplitPair
import Canon.Lemmas.FurtherTheory.TreeChart.VerticalUnion
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.FramedShell
import Canon.Lemmas.Lasagna.Twist.ShellTransport
import Canon.Lemmas.Manifold.GermExtension

/-!
# The product of foam homology from two balls on the two sides of a plane

An isotopy of the sphere that is a translation near the caps of a radial row of two balls moves the
plane between them to the plane `x₀ = 0`.  The drawn links side by side become a split union, and a
reading of the lasagna algebra turns the transport into the map of the movie of the translation.
So the row multiplies two classes by putting their foams side by side, wherever the plane is.

## Main results

* `FurtherTheory.TreeChart.exists_sphereTranslation`: the isotopy of the sphere.
* `FurtherTheory.TreeChart.IsTranslation.isMappedTo`: it moves the vertically framed links.
* `FurtherTheory.TreeChart.eval_pair`: **the value of a radial row of two balls.**
-/

open Set Function Filter Metric Knot GlFoam FoamCat Lasagna
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

/-- **Translations near a compact set** extend to an isotopy of the sphere. -/
theorem exists_sphereTranslation {Q : Set Space} (hQ : IsCompact Q) (u : Space) :
    ∃ (G : ℝ → sphere (0 : R4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : R4) 1) (τ : ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × sphere (0 : R4) 1 => G q.1 q.2) ∧
      (∀ x, G 0 x = x) ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G 1) ∧
      ContDiff ℝ ∞ τ ∧ (∃ ε > 0, (∀ t < ε, τ t = 0) ∧ ∀ t > 1 - ε, τ t = 1) ∧
      ∀ᶠ x in 𝓝ˢ Q, ∀ t, G t (stereoInv x) = stereoInv (x + τ t • u) := by
  obtain ⟨Θ, τ, hΘ, -, hτ, hτ0, hτ1, -, h⟩ := Manifold.exists_supportedFamily_extending
    (f := fun s y => y + s • u) (O := univ) (V := ∅) hQ isOpen_univ (subset_univ _)
    (contDiff_snd.add (contDiff_fst.smul contDiff_const)).contDiffOn (fun y _ => by simp)
    isOpen_univ isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ => (add_left_injective _).injOn) (fun s _ y _ => by
      rw [fderiv_add_const]
      exact fderiv_fun_id (𝕜 := ℝ) (x := y) ▸ bijective_id) fun s _ y _ => .inl (mem_univ _)
  obtain ⟨G, hG, hG0, -, hGΘ⟩ := (hΘ.reparam (a := Link.Isotopy.profile)
    Link.Isotopy.contDiff_profile (Link.Isotopy.profile_of_le (by norm_num))).exists_sphereFamily
  refine ⟨G, τ ∘ Link.Isotopy.profile, hG, hG0,
    preserves_of_isotopicRefl (.of_family (Ψ := G) hG hG0 fun _ => rfl),
    hτ.comp Link.Isotopy.contDiff_profile, ⟨1 / 3, by norm_num, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · rw [comp_apply, Link.Isotopy.profile_of_le ht.le, hτ0]
  · rw [comp_apply, Link.Isotopy.profile_of_ge (by linarith), hτ1]
  · filter_upwards [h] with x hx t
    rw [hGΘ, hx]
    rfl

variable {N : ℕ} {k : Type} [CommRing k]

/-- A diffeomorphism of the sphere that is a translation near a drawn link takes its vertically
framed link to that of the translated one. -/
theorem IsTranslation.isMappedTo {c : ℝ} {X X' : DrawnLink}
    {f : KhR N k X.diagram →ₗ[k] KhR N k X'.diagram} (h : IsTranslation N k c X X' f)
    {K K' : SphereLink} (hK : IsVerticalLink K X.link) (hK' : IsVerticalLink K' X'.link)
    {g : sphere (0 : R4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : R4) 1}
    (hg : ∀ x ∈ X.link.carrier, ∀ᶠ y in 𝓝 x,
      g (stereoInv y) = stereoInv (y + -EuclideanSpace.single 0 c)) : K.IsMappedTo g K' := by
  obtain ⟨⟨hn, hl⟩, -⟩ := h
  have hι := fun z => contMDiff_stereoInv.mdifferentiableAt (x := z) (n := ∞) (by simp)
  have key : ∀ i t (w : Space), tangentMap (𝓡 3) (𝓡 3) g
      (tangentMap (𝓡 3) (𝓡 3) stereoInv (⟨X.link i t, w⟩ : TangentBundle (𝓡 3) Space)) =
        tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨X.link i t - EuclideanSpace.single 0 c, w⟩ :=
    fun i t w => by
      have hev : g ∘ stereoInv =ᶠ[𝓝 (X.link i t)]
          stereoInv ∘ fun y => y + -EuclideanSpace.single 0 c :=
        hg _ (Link.mem_carrier.2 ⟨i, t, rfl⟩)
      have hd : HasFDerivAt (fun y : Space => y + -EuclideanSpace.single 0 c)
        (ContinuousLinearMap.id ℝ Space) (X.link i t) := (hasFDerivAt_id _).add_const _
      rw [← tangentMap_comp_at (⟨X.link i t, w⟩ : TangentBundle (𝓡 3) Space)
        (g.mdifferentiable (by simp) _) (hι _)]
      have e : tangentMap (𝓡 3) (𝓡 3) (g ∘ stereoInv)
          (⟨X.link i t, w⟩ : TangentBundle (𝓡 3) Space) =
          tangentMap (𝓡 3) (𝓡 3) (stereoInv ∘ fun y => y + -EuclideanSpace.single 0 c)
            ⟨X.link i t, w⟩ :=
        Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq (DFunLike.congr_fun hev.mfderiv_eq w))
      rw [e, tangentMap_comp_at _ (hι _) hd.differentiableAt.mdifferentiableAt]
      refine congrArg _ (Bundle.TotalSpace.ext (sub_eq_add_neg _ _).symm (heq_of_eq ?_))
      exact DFunLike.congr_fun (mfderiv_eq_fderiv.trans hd.fderiv) w
  have hd : ∀ i t, deriv (X'.link i) t = deriv (X.link (Fin.cast hn i)) t := fun i t => by
    rw [funext (hl i)]
    exact deriv_sub_const _
  constructor
  · rw [hK.1, hK'.1]
    simp only [toSphere_velocity]
    ext v
    constructor
    · rintro ⟨_, ⟨i, t, a, ha, rfl⟩, rfl⟩
      exact ⟨Fin.cast hn.symm i, t, a, ha, by rw [key, hl, hd]; rfl⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨_, ⟨Fin.cast hn i, t, a, ha, rfl⟩, by rw [key, hl, hd]⟩
  · rw [hK.2, hK'.2]
    ext v
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨Fin.cast hn.symm i, t, by rw [key, hl]; rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨Fin.cast hn i, t, rfl⟩, by rw [key, hl]⟩

variable {A : Theory.{0} k N} {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- **The value of a radial row of two balls**, the one left and the other right of a plane
`x₀ = c`: it multiplies two classes by putting their foams side by side. -/
theorem eval_pair (hA : IsReading A e) {L : Bool → SphereLink} {T : SphereLink}
    {D : Lasagna.Diagram L T} {K : Bool → Set Space} {s : Bool → ℝ} (h : IsRadialRow D K s) {c : ℝ}
    (hK : ∀ x ∈ K false, x 0 < c) (hK' : ∀ x ∈ K true, c < x 0) {X Y Z : DrawnLink}
    (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
    (hZ : IsVerticalLink T Z.link) (hU : IsPair X Y Z) (d : Bool → ℤ × ℤ)
    (v : ∀ b, A.space (L b) (d b)) {z : KhR N k Z.diagram}
    (hz : IsSplitProduct N k (e X _ hX _ (v false)).1 (e Y _ hY _ (v true)).1 z) :
    (e Z T hZ _ (A.evaluate D d v)).1 = z := by
  have hsub : ∀ {b} {W : DrawnLink}, IsVerticalLink (L b) W.link → W.link.carrier ⊆ K b :=
    fun {b W} hW x hx => by
      obtain ⟨y, hy, hxy⟩ := h.mem b (stereoInv x)
        (carrier_eq_of_tangents hW.1 ▸ mem_image_of_mem _ hx)
      rwa [← stereoInv_injective hxy]
  -- the two links and their union are moved to a split union
  obtain ⟨X', Y', Z', f, f', f'', hU', hf, hf', hf'', hinj, hprod⟩ := exists_isTranslation N k
    (fun x hx => hK x (hsub hX hx)) (fun x hx => hK' x (hsub hY hx)) hU
  obtain ⟨G, τ, hG, hG0, hG1, hτ, hτ', hGτ⟩ := exists_sphereTranslation
    ((h.isCompact false).union (h.isCompact true)) (-EuclideanSpace.single 0 c)
  have hτ1 : τ 1 = 1 := by
    obtain ⟨ε, hε, -, h1⟩ := hτ'
    exact h1 1 (by linarith)
  have hnear : ∀ b, K b ⊆ K false ∪ K true := fun b => by
    cases b
    exacts [subset_union_left, subset_union_right]
  -- the isotopy moves the links, and a transport along it is read as the map of the translation
  have hmap : ∀ {W W' : DrawnLink} {φ : KhR N k W.diagram →ₗ[k] KhR N k W'.diagram},
      IsTranslation N k c W W' φ → W.link.carrier ⊆ K false ∪ K true → ∀ {M M' : SphereLink},
      IsVerticalLink M W.link → IsVerticalLink M' W'.link → M.IsMappedTo (G 1) M' :=
    fun hφ hW _ _ hM hM' => hφ.isMappedTo hM hM' fun x hx => by
      filter_upwards [eventually_nhdsSet_iff_forall.1 hGτ x (hW hx)] with y hy
      rw [hy, hτ1, one_smul]
  have hnat : ∀ {W W' : DrawnLink} {φ : KhR N k W.diagram →ₗ[k] KhR N k W'.diagram},
      IsTranslation N k c W W' φ → W.link.carrier ⊆ K false ∪ K true → ∀ {M M' : SphereLink}
      (hM : IsVerticalLink M W.link) (hM' : IsVerticalLink M' W'.link)
      (hMM' : M.IsMappedTo (G 1) M') (p : ℤ × ℤ) (x : A.space M p),
      (e W' M' hM' p (A.transport (G 1) hG1 M M' hMM' p x)).1 = φ (e W M hM p x).1 :=
    fun {W W' φ} hφ hW M M' hM hM' hMM' p x => by
      obtain ⟨S, hS, hSc⟩ := hφ.2 τ hτ hτ'
      refine hA.natural W W' M M' hM hM' (G 1) hG1 hMM' G hG hG0 (fun _ => rfl) S φ
        (fun t _ x => ?_) hS p x
      rw [hSc, carrier_eq_of_tangents hM.1, image_image]
      have hy : ∀ y ∈ W.link.carrier, G t (stereoInv y) =
          stereoInv (y + τ t • -EuclideanSpace.single 0 c) := fun y hy =>
        hGτ.self_of_nhdsSet y (hW hy) t
      have hs : (EuclideanSpace.single 0 (τ t * c) : Space) = τ t • EuclideanSpace.single 0 c := by
        ext i
        simp
      constructor
      · intro hx
        refine ⟨_, hx, (hy _ hx).trans (congrArg _ ?_)⟩
        rw [hs]
        module
      · rintro ⟨y, hyW, hyx⟩
        rw [← stereoInv_injective ((hy y hyW).symm.trans hyx), hs]
        convert hyW using 1
        module
  have hXs := (hsub hX).trans (hnear false)
  have hYs := (hsub hY).trans (hnear true)
  have hZs : Z.link.carrier ⊆ K false ∪ K true := hU.carrier ▸ union_subset hXs hYs
  -- the row is moved with the links
  obtain ⟨M, hM⟩ := exists_isVerticalLink X'
  obtain ⟨M', hM'⟩ := exists_isVerticalLink Y'
  obtain ⟨T', hT'⟩ := exists_isVerticalLink Z'
  obtain ⟨D', hD', hv⟩ := exists_carriedRow A h hG hG0 hG1 (u := -EuclideanSpace.single 0 c)
    (L' := fun b => bif b then M' else M) (T' := T') (fun b => by
      have := eventually_nhdsSet_iff_forall.1 hGτ
      refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
      filter_upwards [this x (hnear b hx)] with y hy
      rw [hy, hτ1, one_smul]) (fun b => by
      cases b
      exacts [hmap hf hXs hX hM, hmap hf' hYs hY hM']) (hmap hf'' hZs hZ hT')
  refine hinj ?_
  rw [← hnat hf'' hZs hZ hT' (hmap hf'' hZs hZ hT'), ← coe_eq_of_of_eq hT' (hv d v)]
  refine eval_pair_of_isSplitUnion hA hD' ?_ ?_ hM hM' hT' hU' d _ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have := hK x hx
    simpa using this
  · rintro _ ⟨x, hx, rfl⟩
    have := hK' x hx
    simpa using this
  · have := hprod _ _ _ hz
    rwa [← hnat hf hXs hX hM (hmap hf hXs hX hM), ← hnat hf' hYs hY hM' (hmap hf' hYs hY hM')]
      at this

end FurtherTheory.TreeChart

end
