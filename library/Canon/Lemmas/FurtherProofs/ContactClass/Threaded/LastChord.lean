/-
The last chord of a threaded knot.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.ChordCurve
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Knot
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.ToPage

/-!
# The last chord

A threaded set without chords goes by an isotopy onto two opposite pages: the root stays on its
page, and the rest goes to the opposite page.  For a knot the rest becomes a chord.

## Main results

* `ContactClass.IsThreaded.exists_toPage`: the isotopy.
* `ContactClass.IsThreadedKnot.exists_lastChord`: the isotopy for a knot.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {B : Set M} {π : M → ℂ} {K : Knot.Link (𝓡 3) M 1} {a b : ℝ}

/-- A curve crosses the binding if it agrees with one that does. -/
theorem exists_isAcross_of_eventuallyEq {γ γ' : ℝ → M} {u : ℝ} (h : γ' =ᶠ[𝓝 u] γ)
    (htr : ∃ f, IsAcross π f (γ u) ∧ (show ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ))) ≠ 0) :
    ∃ f, IsAcross π f (γ' u) ∧ (show ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ' u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ' u (1 : ℝ))) ≠ 0 := by
  obtain ⟨f, hf, hfd⟩ := htr
  let D : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := fun z => mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f z
  have h1 : (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ' u) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u := h.mfderiv_eq
  refine ⟨f, h.self_of_nhds.symm ▸ hf, fun h0 => hfd (Eq.trans ?_ h0)⟩
  exact (congrArg₂ (fun (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)
    (B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) => A (B 1)) (congrArg D h.self_of_nhds) h1).symm

/-- The angle of an open book after a turn by the phase grows like the angle less the phase. -/
theorem im_conj_turn {φ : M → ℝ} {x : M} (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) φ x)
    (hπ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) π x) (h1 : ‖π x‖ = 1) (y : TangentSpace (𝓡 3) x) :
    (conj (Complex.exp ((-φ x : ℝ) * Complex.I) * π x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
      (fun x => Complex.exp ((-φ x : ℝ) * Complex.I) * π x) x y)).im =
      (conj (π x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x y)).im -
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x y) := by
  have h2 : HasDerivAt (fun r : ℝ => Complex.exp ((-r : ℝ) * Complex.I))
      (Complex.exp ((-φ x : ℝ) * Complex.I) * (((-1 : ℝ) : ℂ) * Complex.I)) (φ x) :=
    ((hasDerivAt_id (φ x)).neg.ofReal_comp.mul_const Complex.I).cexp
  have h3 := (h2.hasFDerivAt.hasMFDerivAt.comp x hφ.hasMFDerivAt).mul hπ.hasMFDerivAt
  let e : ℂ := Complex.exp ((-φ x : ℝ) * Complex.I)
  let D : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x y
  let d : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x y
  have h4 : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
      (fun x => Complex.exp ((-φ x : ℝ) * Complex.I) * π x) x y) =
        e * D + π x * (d • (e * (((-1 : ℝ) : ℂ) * Complex.I))) := DFunLike.congr_fun h3.mfderiv y
  have he : conj e * e = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    simp
  have hπ1 : conj (π x) * π x = 1 := by
    rw [Complex.conj_mul', h1]
    simp
  have h5 : conj (e * π x) * (e * D + π x * (d • (e * (((-1 : ℝ) : ℂ) * Complex.I)))) =
      conj (π x) * D - d * Complex.I := by
    rw [map_mul, Complex.real_smul]
    push_cast
    linear_combination (conj (π x) * D - d * Complex.I * (conj (π x) * π x)) * he -
      d * Complex.I * hπ1
  rw [h4]
  refine (congrArg Complex.im h5).trans ?_
  rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {v N : (x : M) → TangentSpace (𝓡 3) x} {φ : M → ℝ}

/-- **A set without chords goes onto two opposite pages.**  The isotopy fixes a neighbourhood of the
root, and pushes the rest of the set to the page of angle `0`.  A field that moves the set forward
goes along. -/
theorem IsThreaded.exists_toPage {Γ T : Set M} {ι : Type*} {c : ι → ℝ → M} {τ : ι → ℝ}
    (hB : IsClosed B) (hv : IsTurningField B π v) (ht : IsThreaded B π v Γ T φ (∅ : Finset ι) c τ)
    (hN : IsForward o B π Γ φ N) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ᶠ x in 𝓝ˢ T, ∀ t, ψ t x = x) ∧ (∀ x ∈ Γ, x ∈ T ∨ ψ 1 x ∉ B ∧ π (ψ 1 x) = 1) ∧
      ∃ N' : (x : M) → TangentSpace (𝓡 3) x,
        (∀ x, N' (ψ 1 x) = (mfderiv (𝓡 3) (𝓡 3) (ψ 1) x (N x) : EuclideanSpace ℝ (Fin 3))) ∧
        (∀ x ∈ T, N' x = N x) ∧ IsForward o B π (ψ 1 '' Γ) (fun _ => Real.pi) N' := by
  have hcover : ∀ x ∈ Γ, x ∈ T ∨ x ∈ positivePart B π φ Γ :=
    fun x hx => (ht.cover x hx).imp_right fun h => h.resolve_right (by simp)
  have hroot0 : ∀ x ∈ T, φ x = 0 := ht.phase_root.self_of_nhdsSet
  obtain ⟨ψ, hψ, hpage, hturn, hfix, -⟩ := exists_isotopy_toPage hv ht.isCompact
    ht.contMDiffAt_phase ht.abs_phase_lt ht.mfderiv_phase ht.isUnfolded fun q hq => by
      rcases hcover q hq with h1 | h1
      · exact (ht.root_page q h1).imp_right fun h2 => Or.inr ⟨hroot0 q h1, h2⟩
      · exact Or.inr (Or.inl h1.2.2)
  have hnear : ∀ᶠ x in 𝓝ˢ T, ∀ t, ψ t x = x := by
    filter_upwards [hfix.filter_mono (nhdsSet_mono ht.root_subset), ht.phase_root] with y h1 h2
    exact h1 h2
  have hfixed : ∀ x ∈ T, ψ 1 x = x := fun x hx => hnear.self_of_nhdsSet x hx 1
  set N' := Manifold.pushFrame (ψ 1) (fun _ : Unit => N) ()
  have hN'x : ∀ x, N' (ψ 1 x) = (mfderiv (𝓡 3) (𝓡 3) (ψ 1) x (N x) : EuclideanSpace ℝ (Fin 3)) :=
    Manifold.pushFrame_apply (ψ 1) (fun _ : Unit => N) ()
  have hN'fix : ∀ x ∈ T, N' x = N x := fun x hx => by
    have h1 : ψ 1 =ᶠ[𝓝 x] id := (hnear.filter_mono (nhds_le_nhdsSet hx)).mono fun y h => h 1
    have h2 := hN'x x
    rw [hfixed x hx] at h2
    refine h2.trans ?_
    rw [h1.mfderiv_eq, mfderiv_id]
    rfl
  refine ⟨ψ, hψ, hnear, fun x hx => (hcover x hx).imp_right (hpage x), N', hN'x, hN'fix,
    Manifold.contMDiff_pushFrame (ψ 1) (fun _ : Unit => N) () hN.contMDiff, ?_, ?_⟩
  · rintro _ ⟨x, hxΓ, rfl⟩ hxB
    have hx : x ∉ B := fun hx => by
      rcases hcover x hxΓ with h1 | h1
      · exact hxB ((hfixed x h1).symm ▸ hx)
      · exact h1.2.1 hx
    have h1 : π ∘ ψ 1 =ᶠ[𝓝 x] fun y => Complex.exp ((-φ y : ℝ) * Complex.I) * π y := by
      filter_upwards [hturn.filter_mono (nhds_le_nhdsSet hxΓ), hB.isOpen_compl.mem_nhds hx]
        with y hy hyB
      exact (hy hyB).2
    have h2 := mfderiv_comp_apply x ((hv.contMDiffAt _ hxB).mdifferentiableAt (by simp))
      ((ψ 1).contMDiff.mdifferentiable (by simp) x) (N x)
    have h3 := im_conj_turn (π := π) ((ht.contMDiffAt_phase.self_of_nhdsSet x hxΓ).mdifferentiableAt
      (by simp)) ((hv.contMDiffAt x hx).mdifferentiableAt (by simp)) ?_ (N x)
    · have h4 := hN.phase_lt x hxΓ hx
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (ψ 1 x)
      have h5 : D (N' (ψ 1 x)) = mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
          (fun y => Complex.exp ((-φ y : ℝ) * Complex.I) * π y) x (N x) :=
        (congrArg D (hN'x x)).trans (h2.symm.trans (DFunLike.congr_fun h1.mfderiv_eq (N x)))
      have h6 : 0 < (conj (π (ψ 1 x)) * D (N' (ψ 1 x))).im := by
        rw [h5, show π (ψ 1 x) = _ from h1.self_of_nhds]
        exact lt_of_lt_of_eq (sub_pos.2 h4) h3.symm
      rw [mfderiv_const]
      exact h6
    · rcases hcover x hxΓ with h1 | h1
      · rw [(ht.root_page x h1).resolve_left hx, norm_neg, norm_one]
      · rw [h1.2.2, Complex.norm_exp_ofReal_mul_I]
  · rintro _ ⟨x, hxΓ, rfl⟩ hxB
    have hx : x ∈ T := (hcover x hxΓ).resolve_right fun h1 => (hpage x h1).1 hxB
    rw [hfixed x hx] at hxB ⊢
    rw [hN'fix x hx]
    exact hN.isBindingVector x hxΓ hxB

/-- **The last chord.**  A threaded knot without chords is carried by an isotopy, which fixes the
root, to a knot in two opposite pages, for which the rest of the knot is a chord of phase `π`.  A
field that moves the knot forward goes along. -/
theorem IsThreadedKnot.exists_lastChord {ι : Type*} {c : ι → ℝ → M} {τ : ι → ℝ} (hB : IsClosed B)
    (hv : IsTurningField B π v) (h : IsThreadedKnot B π v K a b φ (∅ : Finset ι) c τ)
    (hN : IsForward o B π (range (K 0)) φ N) (hK : IsNullField K N) :
    ∃ (K' : Knot.Link (𝓡 3) M 1) (N' : (x : M) → TangentSpace (𝓡 3) x),
      IsForward o B π (range (K' 0)) (fun _ => Real.pi) N' ∧ IsNullField K' N' ∧
      IsChord B π (fun _ => Real.pi) (range (K' 0))
        (fun s => K' 0 (b + s * (a + 2 * Real.pi - b))) Real.pi ∧
      (∀ u ∈ Icc a b, K' 0 u = K 0 u) ∧
      (∀ u ∈ Ioo b (a + 2 * Real.pi), K' 0 u ∉ B ∧ π (K' 0 u) = 1) ∧
      ∀ u, K' 0 u ∈ B → ∃ f, IsAcross π f (K' 0 u) ∧ (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (K' 0 u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K' 0) u (1 : ℝ))) ≠ 0 := by
  have ht := h.isThreaded
  obtain ⟨ψ, -, hnear, hpage, N', hN'x, -, hN'⟩ := ht.exists_toPage hB hv hN
  have hfixed : ∀ x ∈ K 0 '' Icc a b, ψ 1 x = x := fun x hx => hnear.self_of_nhdsSet x hx 1
  have hKu : ∀ u, K.mapDiffeo (ψ 1) 0 u = ψ 1 (K 0 u) := K.mapDiffeo_apply (ψ 1) 0
  have hmem : ∀ u ∈ Ioo b (a + 2 * Real.pi), ψ 1 (K 0 u) ∉ B ∧ π (ψ 1 (K 0 u)) = 1 :=
    fun u hu => by
      refine (hpage _ ⟨u, rfl⟩).resolve_left ?_
      rintro ⟨t, ht, htu⟩
      have h1 := ((isEmbeddedOff_knot K).eq_or_mem_of_lt (by linarith [ht.2, hu.1])
        (by linarith [ht.1, hu.2]) htu).resolve_right fun h => h.1
      linarith [ht.2, hu.1]
  have htr : ∀ u, K.mapDiffeo (ψ 1) 0 u ∈ B → ∃ f, IsAcross π f (K.mapDiffeo (ψ 1) 0 u) ∧
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (K.mapDiffeo (ψ 1) 0 u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K.mapDiffeo (ψ 1) 0) u (1 : ℝ))) ≠ 0 := fun u hu => by
    have hx : K 0 u ∈ K 0 '' Icc a b :=
      (hpage _ ⟨u, rfl⟩).resolve_right fun h1 => h1.1 (hKu u ▸ hu)
    have h1 : K.mapDiffeo (ψ 1) 0 =ᶠ[𝓝 u] K 0 := by
      filter_upwards [(K.contMDiff 0).continuous.continuousAt.eventually
        (hnear.filter_mono (nhds_le_nhdsSet hx))] with t ht
      rw [hKu, ht]
    exact exists_isAcross_of_eventuallyEq h1 (h.transverse u (h1.self_of_nhds ▸ hu))
  have hrange : range (K.mapDiffeo (ψ 1) 0) = ψ 1 '' range (K 0) := by
    rw [← range_comp]
    exact congrArg range (funext hKu)
  have hper : ∀ u, K.mapDiffeo (ψ 1) 0 (u + 2 * Real.pi) = K.mapDiffeo (ψ 1) 0 u :=
    (K.mapDiffeo (ψ 1)).periodic 0
  have hroot : ∀ u ∈ Ioo a b,
      K.mapDiffeo (ψ 1) 0 u ∈ positivePart B π (fun _ => Real.pi) (range (K.mapDiffeo (ψ 1) 0)) :=
    fun u hu => by
      have hx : K 0 u ∈ K 0 '' Icc a b := ⟨u, Ioo_subset_Icc_self hu, rfl⟩
      refine ⟨⟨u, rfl⟩, ?_⟩
      rw [hKu, hfixed _ hx, Complex.exp_pi_mul_I]
      exact ⟨h.apply_notMem u hu, (ht.root_page _ hx).resolve_left (h.apply_notMem u hu)⟩
  refine ⟨K.mapDiffeo (ψ 1), N', hrange ▸ hN', ?_, (isEmbeddedOff_knot _).isChord h.lt_add
    (by linarith [h.lt]) (fun _ _ => notMem_empty _) ?_ ?_ (fun u hu => ?_) (sub_pos.2 h.lt)
    (fun u hu => ?_) (fun _ _ => Eventually.of_forall fun _ => rfl) htr, fun u hu => ?_,
    fun u hu => ?_, htr⟩
  · obtain ⟨A, hA, hper, hA0, hAN, hnull⟩ := hK
    refine ⟨ψ 1 ∘ A, (ψ 1).contMDiff.comp hA, fun u s => congrArg (ψ 1) (hper u s),
      fun u => (congrArg (ψ 1) (hA0 u)).trans (hKu u).symm, fun u => ?_, ?_⟩
    · let D : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
        mfderiv (𝓡 3) (𝓡 3) (ψ 1) x
      have h1 := mfderiv_comp_apply (u, (0 : ℝ))
        ((ψ 1).contMDiff.mdifferentiable (by simp) (A (u, 0)))
        (hA.mdifferentiable (by simp) (u, (0 : ℝ))) ((0 : ℝ), (1 : ℝ))
      have h2 : D (A (u, 0)) = D (K 0 u) := congrArg D (hA0 u)
      have h3 : N' (K.mapDiffeo (ψ 1) 0 u) = D (K 0 u) (N (K 0 u)) := by
        rw [hKu]
        exact hN'x (K 0 u)
      exact h1.trans ((congrArg (D (A (u, 0))) (hAN u)).trans
        ((DFunLike.congr_fun h2 _).trans h3.symm))
    · filter_upwards [hnull] with s ⟨D, hD, hDA, hDoff⟩
      exact ⟨ψ 1 ∘ D, (ψ 1).continuous.comp hD, fun u => congrArg (ψ 1) (hDA u),
        fun z u h => hDoff z u ((ψ 1).injective h)⟩
  · rw [hKu, hfixed _ ⟨b, ⟨h.lt.le, le_rfl⟩, rfl⟩]
    exact h.apply_right_mem
  · rw [hper, hKu, hfixed _ ⟨a, ⟨le_rfl, h.lt.le⟩, rfl⟩]
    exact h.apply_left_mem
  · rw [hKu, Complex.exp_pi_mul_I, neg_neg]
    exact hmem u hu
  · rcases hu with hu | hu
    · exact hroot u ⟨by linarith [hu.1], hu.2⟩
    · have h2 := hroot (u - 2 * Real.pi) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [← hper, sub_add_cancel] at h2
  · rw [hKu, hfixed _ ⟨u, hu, rfl⟩]
  · rw [hKu]
    exact hmem u hu

end FurtherProofs.ContactClass
