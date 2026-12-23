import Canon.Bridge.Proofs.Clasper.BraidBallBack
import Canon.Bridge.Proofs.Clasper.BraidBallForth
import Canon.Lemmas.Links2.Clasper.ReplacesStrands

/-!
# The replacement of straight strands by a braid

Two links may be compared in the standard box of an embedded ball, where one of them runs in the
sliding strands of a word, or in an embedded cylinder, where it runs in any braid of the class of
the word. Up to isotopy these are the same relation.

## Main results

* `Published2.Links.Clasper.exists_replacesStrands_iff`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Clasper

open Canon.BraidWord (SeesBraidIn IsStrands box componentSet)
open _root_.Clasper _root_.Clasper.BraidBall
open Published2.Clasper (ReplacesStrands replacesStrands_iff)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M}

/-! ### Links that agree outside a set -/

section Outside

variable {B : Set M} {γ γ' : Link J M P c}
  (harc : ∀ j, ∃ φ : Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1,
    φ (0 : unitInterval) = (0 : unitInterval) ∧
      ∀ t, γ.arc j (φ t) ∉ B ∨ γ'.arc j t ∉ B → γ'.arc j t = γ.arc j (φ t))
  (hcirc : ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ, (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
    ∀ s, γ.toFun j (φ s) ∉ B ∨ γ'.toFun j s ∉ B → γ'.toFun j s = γ.toFun j (φ s))

include harc hcirc

/-- Near an interior point the second link follows a smooth path on the first one. -/
private theorem exists_follow (q : Canon.ComponentParam c a) (hq : q.IsValid)
    (hint : J.IsInteriorPoint (q.point γ'.toProperLink.circle γ'.toProperLink.arc)) :
    ∃ g : ℝ → M, ContMDiffAt 𝓘(ℝ) J ∞ g q.2 ∧ ∀ᶠ s in 𝓝 q.2, g s ∈ γ.toProperLink.image ∧
      (g s ∉ B ∨ q.curve γ'.toProperLink.circle γ'.toProperLink.arc s ∉ B →
        q.curve γ'.toProperLink.circle γ'.toProperLink.arc s = g s) := by
  obtain ⟨j | j, t⟩ := q
  · obtain ⟨φ, -, hφ⟩ := hcirc j
    refine ⟨fun s => γ.toFun j (φ (2 * Real.pi * s)),
      ((γ.toLink.contMDiff j).comp (φ.contMDiff.comp
        (contDiff_const.mul contDiff_id).contMDiff)).contMDiffAt,
      Eventually.of_forall fun s => ⟨?_, hφ _⟩⟩
    rw [Link.image_toProperLink]
    exact γ.circle_mem_carrier j _
  · obtain ⟨φ, -, hφ⟩ := harc j
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝 t := by
      have hne : ¬(t = 0 ∨ t = 1) := fun ht =>
        (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
          ((γ'.toProperLink.isProperLinkFamily.arc_boundary j t hq).2 ht)
      push Not at hne
      exact Icc_mem_nhds (lt_of_le_of_ne hq.1 (Ne.symm hne.1)) (lt_of_le_of_ne hq.2 hne.2)
    refine ⟨fun s => γ.arc j (φ (projIcc 0 1 zero_le_one s)),
      (((γ.arc_contMDiff j).comp φ.contMDiff).comp_contMDiffOn contMDiffOn_projIcc).contMDiffAt hI,
      Eventually.of_forall fun s => ⟨?_, hφ _⟩⟩
    rw [Link.image_toProperLink]
    exact γ.arc_mem_carrier j _

/-- The components of the two links cover the same points outside the set. -/
private theorem componentSet_sdiff (i : Fin c ⊕ Fin a) :
    componentSet γ.toProperLink i \ B = componentSet γ'.toProperLink i \ B := by
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rcases i with j | j <;> ext x <;> constructor <;> rintro ⟨hx, hxb⟩ <;> refine ⟨?_, hxb⟩
  · obtain ⟨φ, -, hφ⟩ := hcirc j
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, ht : φ t = 2 * Real.pi * s⟩ := φ.surjective (2 * Real.pi * s)
    refine ⟨t / (2 * Real.pi), ?_⟩
    change γ'.toFun j (2 * Real.pi * (t / (2 * Real.pi))) = _
    rw [mul_div_cancel₀ _ h2π, hφ t (Or.inl (by rw [ht]; exact hxb)), ht]
    rfl
  · obtain ⟨φ, -, hφ⟩ := hcirc j
    obtain ⟨s, rfl⟩ := hx
    refine ⟨φ (2 * Real.pi * s) / (2 * Real.pi), ?_⟩
    change γ.toFun j (2 * Real.pi * (φ (2 * Real.pi * s) / (2 * Real.pi))) = _
    rw [mul_div_cancel₀ _ h2π]
    exact (hφ _ (Or.inr hxb)).symm
  · obtain ⟨φ, -, hφ⟩ := harc j
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht : φ t = projIcc 0 1 zero_le_one s⟩ := φ.surjective (projIcc 0 1 zero_le_one s)
    refine ⟨t, t.2, ?_⟩
    change γ'.arc j (projIcc 0 1 zero_le_one (t : ℝ)) = _
    rw [projIcc_val, hφ t (Or.inl (by rw [ht]; exact hxb)), ht]
    rfl
  · obtain ⟨φ, -, hφ⟩ := harc j
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨φ (projIcc 0 1 zero_le_one s), (φ (projIcc 0 1 zero_le_one s)).2, ?_⟩
    change γ.arc j (projIcc 0 1 zero_le_one (φ (projIcc 0 1 zero_le_one s) : ℝ)) = _
    rw [projIcc_val]
    exact (hφ _ (Or.inr hxb)).symm

omit harc in
/-- The circles of the two links run in the same direction outside a closed set. -/
private theorem exists_sameRay (hB : IsClosed B) (j : Fin c) (t : ℝ)
    (ht : γ'.toProperLink.circle j t ∉ B) :
    ∃ s, γ.toProperLink.circle j s = γ'.toProperLink.circle j t ∧
      SameRay ℝ (Canon.curveVelocity J (γ.toProperLink.circle j) s : EuclideanSpace ℝ (Fin 3))
        (Canon.curveVelocity J (γ'.toProperLink.circle j) t) := by
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨φ, hper, hφ⟩ := hcirc j
  have hφd : Differentiable ℝ φ := (contMDiff_iff_contDiff.1 φ.contMDiff).differentiable (by simp)
  set u : ℝ → ℝ := fun s => φ (2 * Real.pi * s) / (2 * Real.pi)
  have hu : HasDerivAt u (deriv φ (2 * Real.pi * t)) t := by
    refine (((hφd _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi))).div_const (2 * Real.pi)).congr_deriv ?_
    simp only [id, mul_one]
    field_simp
  have hev : γ'.toProperLink.circle j =ᶠ[𝓝 t] γ.toProperLink.circle j ∘ u := by
    filter_upwards [(γ'.toProperLink.isProperLinkFamily.circle_smooth j).continuous.continuousAt
      |>.eventually_mem (hB.isOpen_compl.mem_nhds ht)] with s hs
    change γ'.toFun j (2 * Real.pi * s) = γ.toFun j (2 * Real.pi * u s)
    rw [mul_div_cancel₀ _ h2π]
    exact hφ _ (Or.inr hs)
  refine ⟨u t, hev.self_of_nhds.symm, ?_⟩
  have hv := Canon.curveVelocity_comp (I := J) (γ := γ.toProperLink.circle j) (h := u) (t := t)
    ((γ.toProperLink.isProperLinkFamily.circle_smooth j).mdifferentiableAt (by simp))
    hu.differentiableAt
  rw [hu.deriv] at hv
  rw [show (Canon.curveVelocity J (γ'.toProperLink.circle j) t : EuclideanSpace ℝ (Fin 3)) =
      Canon.curveVelocity J (γ.toProperLink.circle j ∘ u) t by
    simp only [Canon.curveVelocity, hev.mfderiv_eq]; rfl, hv]
  exact SameRay.sameRay_pos_smul_right _ (deriv_pos_of_diffeomorph_of_add_two_pi φ hper _)

end Outside

/-! ### From the cylinder to the ball -/

variable {n : ℕ}

/-- The paths of a link in the box are smooth when they rest in their slots beyond the ends of the
box, as the link follows there one that is straight in the box. -/
private theorem exists_straight_ends {e : EuclideanSpace ℝ (Fin 3) → M}
    {L L' : Canon.ProperLink J M c a} (hS : SeesBraidIn e ([] : Canon.BraidWord n) L)
    {g : Fin n → ℝ → ℂ} (hg : ∀ k, ContDiff ℝ ∞ (g k))
    (hend : ∀ k, g k 0 = (k.val : ℂ) ∧ g k 1 = (k.val : ℂ))
    (hinj : ∀ z ∈ Icc (0 : ℝ) 1, Injective fun k => g k z)
    (hbox : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1,
      -1 / 2 < (g k z).re ∧ (g k z).re < n - 1 / 2 ∧ |(g k z).im| < 1)
    (hin : L'.image ∩ e '' box n = e '' ⋃ k, lift g k '' Icc 0 1)
    (hfollow : ∀ q : Canon.ComponentParam c a, q.IsValid →
      J.IsInteriorPoint (q.point L'.circle L'.arc) → ∃ r : ℝ → M, ContMDiffAt 𝓘(ℝ) J ∞ r q.2 ∧
        ∀ᶠ s in 𝓝 q.2, r s ∈ L.image ∧ (r s ∉ e '' box n ∨
          q.curve L'.circle L'.arc s ∉ e '' box n → q.curve L'.circle L'.arc s = r s)) :
    ∃ f : Fin n → ℝ → ℂ, (∀ k, ContDiff ℝ ∞ (f k)) ∧ (∀ k, ∀ z ∈ Icc (0 : ℝ) 1, f k z = g k z) ∧
      ∀ k, ∀ z ∉ Ioo (0 : ℝ) 1, f k z = (k.val : ℂ) := by
  classical
  obtain ⟨η, hηs, -, -, hη⟩ := exists_inverse_widen n
  have hline : ∀ k : Fin n, η ((k.val : ℝ) + 1) = k.val := fun k => by rw [← widen_natCast k, hη]
  have hsm := contDiff_piecewise hS (G := lift g)
    (fun k => by
      exact (contDiff_lift_family (F := fun _ => g) ((hg k).comp contDiff_snd)).comp
        (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id))
    (fun k z => lift_two _ k z)
    (fun k z hz => by
      have hn : n ≠ 0 := fun h => absurd k.isLt (by omega)
      obtain ⟨h₀, h₁, h₂⟩ := hbox k z hz
      rw [abs_lt] at h₂
      simp only [lift, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨(widen_ends hn).1 ▸ strictMono_widen n h₀, (widen_ends hn).2 ▸ strictMono_widen n h₁⟩,
        h₂⟩)
    (fun p q z hz h => by
      have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp only [lift, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
      exact hinj z hz (Complex.ext ((strictMono_widen n).injective h₀) h₁))
    (fun k z hz => by
      rcases hz with rfl | rfl
      exacts [lift_eq_straight (hend k).1, lift_eq_straight (hend k).2]) hin hfollow
  set F := fun k => (Icc (0 : ℝ) 1).piecewise (lift g k)
    (Canon.BraidWord.strand ([] : Canon.BraidWord n) k)
  have hval : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1,
      (η (F k z 0) : ℂ) + ((F k z 1 : ℝ) : ℂ) * Complex.I = g k z := fun k z hz => by
    apply Complex.ext <;> simp [F, piecewise_eq_of_mem _ _ _ hz, lift, hη]
  refine ⟨fun k z => (η (F k z 0) : ℂ) + ((F k z 1 : ℝ) : ℂ) * Complex.I, fun k => ?_, hval,
    fun k z hz => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (hηs.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (hsm k)))).add
      ((Complex.ofRealCLM.contDiff.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (hsm k))).mul contDiff_const)
  · by_cases hz' : z ∈ Icc (0 : ℝ) 1
    · simp only [hval k z hz']
      simp only [mem_Ioo, not_and_or, not_lt] at hz
      rcases hz with hz | hz
      · rw [le_antisymm hz hz'.1, (hend k).1]
      · rw [le_antisymm hz'.2 hz, (hend k).2]
    · apply Complex.ext <;>
        simp [F, piecewise_eq_of_notMem _ _ _ hz', Canon.BraidWord.strand_nil, hline]

/-- A link in which straight strands in a cylinder are replaced by a braid is isotopic to one in
which straight strands in a ball are replaced by the strands of any word for this braid. -/
private theorem exists_replacesBraid {o : Manifold.Orientation J M} {γ γ' : Link J M P c}
    (hn : n ≠ 0) {b : Braid.PureBraidGroup n} {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = b) (h : ReplacesStrands o γ γ' b) :
    ∃ L', γ'.toProperLink.IsIsotopic L' ∧ L'.ReplacesBraid o.toOther w γ.toProperLink := by
  obtain ⟨β, i, hβ, hi, ho, hinj, hL, hL', harc, hcirc⟩ := replacesStrands_iff.1 h
  obtain ⟨e, hpos, hB, he⟩ := exists_chart o hn hi ho hinj
  obtain ⟨v, Γ, hv, hΓ, hends, hΓinj, hbox, hgeo, rfl⟩ := hβ
  rw [← hB, ← Link.image_toProperLink] at hL hL'
  simp only [← hB] at harc hcirc
  -- the words are pure
  have hperm : ∀ {u : List (Fin (n - 1) × Bool)}, Braid.BraidGroup.mk n (FreeGroup.mk u) = b →
      Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord u) = 1 := fun hu => by
    rw [← Braid.groupEquiv_mk, Braid.toPerm_groupEquiv, hu]
    exact MonoidHom.mem_ker.1 b.2
  have hsp : Braid.strandPerm v = 1 := by
    rw [Braid.strandPerm_eq_toPerm_inv, hv, MonoidHom.mem_ker.1 b.2, inv_one]
  have h0 : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, Γ 0 k s = Braid.strand v k ((v.length : ℝ) * s) :=
    Braid.strand_of_geometricBraid_eq hΓ hends hgeo
  have hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, Γ u k 0 = (k.val : ℂ) ∧ Γ u k 1 = (k.val : ℂ) :=
    fun u hu k => ⟨(hends u hu k).1, by
      rw [(hends u hu k).2, h0 k 1 (by simp), mul_one, Braid.strand_length, hsp,
        Equiv.Perm.coe_one, id]⟩
  -- the first link is straight in the ball
  have hS : SeesBraidIn e ([] : Canon.BraidWord n) γ.toProperLink := by
    refine ⟨hpos.1, hpos.2.1, hpos.bijective_mfderiv, by simp [Canon.BraidGroup.ofWord], ?_⟩
    have := image_paths he (f := fun k _ => (k.val : ℂ)) fun k s _ => by
      have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      have : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      simp
      exact ⟨by linarith, by linarith⟩
    simp only [Complex.natCast_re, Complex.natCast_im] at this
    rw [hL, Braid.geometricBraid_nil, this]
    refine congrArg (e '' ·) (iUnion_congr fun k => image_congr fun z _ => lift_eq_straight rfl)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hrev : ∀ z ∈ Icc (0 : ℝ) 1, 1 - z ∈ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hin := hL'.trans (image_paths he fun k s hs => hbox 1 h1 s hs k)
  -- the strands of the second link, continued straight
  obtain ⟨f, hfs, hf₁, hf₀⟩ := exists_straight_ends hS (g := fun k z => Γ 1 k (1 - z))
    (fun k => (hΓ k).comp (contDiff_const.prodMk (contDiff_const.sub contDiff_id)))
    (fun k => by simp [hend 1 h1 k]) (fun z hz => hΓinj 1 h1 _ (hrev z hz))
    (fun k z hz => hbox 1 h1 _ (hrev z hz) k) hin (exists_follow harc hcirc)
  have hP : IsStrands (lift f) := isStrands_lift hfs hf₀
    (fun p z hz => by rw [hf₁ p z hz]; exact hbox 1 h1 _ (hrev z hz) p)
    fun z hz => by simp only [hf₁ _ _ hz]; exact hΓinj 1 h1 _ (hrev z hz)
  have hiso : (hS.relinkLink hP).IsIsotopic γ'.toProperLink :=
    isIsotopic_relinkLink_of_components hS hP
      (hin.trans (congrArg (e '' ·) (iUnion_congr fun p => image_congr fun z hz => by
        simp only [lift, hf₁ p z hz])))
      (componentSet_sdiff harc hcirc) (exists_sameRay hcirc hS.isClosed_image_box) fun i =>
      ⟨by simp [γ.arc_zero, γ'.arc_zero], by simp [γ.arc_one, γ'.arc_one]⟩
  -- the strands of the two words
  have hQ : ∀ {u : List (Fin (n - 1) × Bool)}, Braid.BraidGroup.mk n (FreeGroup.mk u) = b →
      IsStrands (Canon.BraidWord.strand u) := fun hu =>
    Canon.BraidWord.isStrands_strand_of_toPerm (hperm hu)
  have hword : (hS.relinkLink (hQ hv)).IsIsotopic (hS.relinkLink (hQ hw)) := by
    refine Canon.BraidWord.isIsotopic_of_type_eq ?_
    have := hS.relinkClass_congr hpos (v := v) (v' := w) (pre := []) (post := [])
      (by rw [← Braid.groupEquiv_mk, ← Braid.groupEquiv_mk, hv, hw])
      Canon.BraidWord.isSigned_nil Canon.BraidWord.isSigned_nil
      (by simp [Canon.BraidWord.Layer.bottom_ofWord, hperm hv])
    simpa [Canon.BraidWord.Layer.strand_eq_strands, hS.relinkClass_eq (hQ hv),
      hS.relinkClass_eq (hQ hw)] using this
  refine ⟨hS.relinkLink (hQ hw), .trans _ _ _ (.symm _ _ hiso) (.trans _ _ _
    (isIsotopic_relinkLink_word hS hsp hΓ hend hΓinj hbox h0 hfs hf₁ hf₀ hP (hQ hv)) hword),
    e, hpos, image_relinkLink_inter hS (hQ hw), hS.inter_box,
    Canon.BraidWord.agreeOutside_of_eq hS.isClosed_image_box
      (fun j t hor => relink_eq_self hS (hQ hw) (Canon.BraidWord.circle_mem_image _ j t) hor.symm)
      (fun j t ht hor => relink_eq_self hS (hQ hw) (Canon.BraidWord.arc_mem_image _ j ht) hor.symm)
      fun j => ⟨?_, ?_⟩⟩
  · exact hS.relink_of_isBoundaryPoint _
      ((γ.toProperLink.isProperLinkFamily.arc_boundary j 0 (by simp)).2 (Or.inl rfl))
  · exact hS.relink_of_isBoundaryPoint _
      ((γ.toProperLink.isProperLinkFamily.arc_boundary j 1 (by simp)).2 (Or.inr rfl))

/-! ### From the ball to the cylinder -/

/-- The paths of the strands of a word, between its half turns and its slides. -/
private def blendPath (w : List (Fin (n - 1) × Bool)) (v : ℝ) (k : Fin n) (s : ℝ) : ℂ :=
  blend w (1 - v) k ((w.length : ℝ) * s)

/-- The points of the slides of a pure word, in the standard box. -/
private def slideBraid (w : List (Fin (n - 1) × Bool)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
    p = !₂[(blendPath w 1 k s).re, (blendPath w 1 k s).im, 1 - s]}

/-- The slides of a pure word make up a braid of its class. -/
private theorem isGeometricBraidOf_slideBraid {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.strandPerm w = 1) :
    Braid.IsGeometricBraidOf (Braid.BraidGroup.mk n (FreeGroup.mk w)) (slideBraid w) := by
  have hu : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → 1 - v ∈ Icc (0 : ℝ) 1 := fun hv =>
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  refine ⟨w, blendPath w, rfl, fun k => (contDiff_blend w k).comp
    ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)),
    fun v _ k => ⟨?_, ?_⟩, fun v hv s _ => blend_injective w (hu hv) _,
    fun v hv s _ k => blend_mem w (hu hv) k _, ?_, rfl⟩
  · simp only [blendPath, mul_zero]
    exact blend_of_outside hw _ k (Or.inl le_rfl)
  · simp only [blendPath, mul_one]
    rw [blend_of_outside hw _ k (Or.inr le_rfl), blend_of_outside hw _ k (Or.inr le_rfl)]
  · simp only [blendPath, sub_zero, blend_one]
    rfl

/-- In a ball that a link meets in straight strands, the strands of a pure word replace them in a
cylinder by the braid of the word. -/
private theorem replacesStrands_relinkLink {o : Manifold.Orientation J M} {γ γ' : Link J M P c}
    {e : EuclideanSpace ℝ (Fin 3) → M} (hpos : Canon.Skein.IsPositiveEmbedding o.toOther e)
    {g : Canon.ProperLink J M c a} (hS : SeesBraidIn e ([] : Canon.BraidWord n) g)
    {b : Braid.PureBraidGroup n} {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = b) (hQ : IsStrands (Canon.BraidWord.strand w))
    (h₁ : ∀ i b, g.arc i (fromEnd b 0) = P (i, b))
    (h₂ : ∀ i b, (hS.relinkLink hQ).arc i (fromEnd b 0) = P (i, b)) :
    ReplacesStrands o (γ.ofProperLink g h₁) (γ'.ofProperLink (hS.relinkLink hQ) h₂) b := by
  have hβ := isGeometricBraidOf_slideBraid (w := w) (by
    rw [Braid.strandPerm_eq_toPerm_inv, hw, MonoidHom.mem_ker.1 b.2, inv_one])
  rw [hw] at hβ
  set i : EuclideanSpace ℝ (Fin 3) → M := e ∘ fun x => x + shift with hi
  have hnil : Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)) ⊆ Braid.braidBox n :=
    (Braid.isGeometricBraidOf_geometricBraid _).subset_braidBox
  have himgNil : i '' Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)) =
      e '' Canon.BraidWord.geometricBraid ([] : Canon.BraidWord n) := by
    rw [Braid.geometricBraid_nil, hi, image_comp]
    have := image_shift_paths (n := n) (f := fun k _ => (k.val : ℂ))
      (G := Canon.BraidWord.strand ([] : Canon.BraidWord n))
      fun k z _ => by simp [Canon.BraidWord.strand_nil]
    simp only [Complex.natCast_re, Complex.natCast_im] at this
    rw [this]
    rfl
  have himgβ : i '' slideBraid w = e '' Canon.BraidWord.geometricBraid w := by
    rw [hi, image_comp, slideBraid, image_shift_paths (f := blendPath w 1)
      (G := Canon.BraidWord.strand w) fun k z _ => ?_]
    · rfl
    · simp [blendPath, blend, Canon.BraidWord.strand]
  have hsub : i '' Braid.braidBox n ⊆ e '' box n := by
    rw [hi, image_comp]
    exact image_mono (image_shift_braidBox_subset n)
  have hinter : ∀ {X : Set M} {S : Set (EuclideanSpace ℝ (Fin 3))}, S ⊆ Braid.braidBox n →
      X ∩ e '' box n = i '' S → X ∩ i '' Braid.braidBox n = i '' S := fun {X S} hS hX => by
    rw [← inter_eq_right.2 hsub, ← inter_assoc, hX, inter_eq_left.2 (image_mono hS)]
  -- outside the cylinder the strands are kept
  have hkey : ∀ x ∈ g.image, x ∉ i '' Braid.braidBox n ∨ Canon.BraidWord.relink e
      (Canon.BraidWord.strand ([] : Canon.BraidWord n)) (Canon.BraidWord.strand w) x ∉
        i '' Braid.braidBox n → Canon.BraidWord.relink e
          (Canon.BraidWord.strand ([] : Canon.BraidWord n)) (Canon.BraidWord.strand w) x = x := by
    intro x hx hor
    rcases hS.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hb'
    · rw [hS.relink_strand _ p hz] at hor
      refine (hor.elim (fun h' => h' ?_) fun h' => h' ?_).elim
      · exact image_mono hnil (himgNil.symm.subset
          (mem_image_of_mem e (mem_iUnion.2 ⟨p, z, hz, rfl⟩)))
      · exact image_mono hβ.subset_braidBox (himgβ.symm.subset
          (mem_image_of_mem e (mem_iUnion.2 ⟨p, z, hz, rfl⟩)))
    · exact SeesBraidIn.relink_of_notMem _ hb'
  refine replacesStrands_iff.2 ⟨slideBraid w, i, hβ,
    hpos.2.1.comp (contDiff_id.add contDiff_const).contMDiff, ?_, ?_, ?_, ?_,
    fun j => ⟨Diffeomorph.refl _ _ _, rfl, fun t ht => ?_⟩,
    fun j => ⟨Diffeomorph.refl _ _ _, fun s => rfl, fun s hs => ?_⟩⟩
  · refine ((Manifold.Orientation.euclidean 3).preserves_toOther_iff o i).1 ?_
    rw [Manifold.Orientation.toOther_euclidean]
    refine hpos.isOrientationPreserving.comp ?_ (hpos.2.1.mdifferentiable (by simp))
      ((contDiff_id.add contDiff_const).contMDiff.mdifferentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    rw [← Manifold.Orientation.toOther_euclidean]
    exact ((Manifold.Orientation.euclidean 3).preserves_toOther_iff _ _).2
      (Link.preserves_euclidean_add_const shift)
  · exact (hpos.1.injective.comp (add_left_injective shift)).injOn
  · rw [Link.carrier_ofProperLink]
    exact hinter hnil (hS.inter_box.trans himgNil.symm)
  · rw [Link.carrier_ofProperLink]
    exact hinter hβ.subset_braidBox ((image_relinkLink_inter hS hQ).trans himgβ.symm)
  · exact hkey _ (Canon.BraidWord.arc_mem_image g j t.2) ht
  · exact hkey _ (Canon.BraidWord.circle_mem_image g j _) hs

/-- **The replacements of strands by a braid agree.** Let `w` be a word for the pure braid `b`. Up
to isotopies that fix the ends, two links are related by `b` in the sense of
`Published2.Clasper.ReplacesStrands` exactly when the second and the first one, with circles of
period one, are related by `w` in the sense of `Canon.ProperLink.ReplacesBraid`. -/
theorem exists_replacesStrands_iff {o : Manifold.Orientation J M} {γ γ' : Link J M P c}
    {b : Braid.PureBraidGroup n} {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = b) :
    (∃ γ₀ γ₀' : Link J M P c, γ.Equivalent γ₀ ∧ γ'.Equivalent γ₀' ∧ ReplacesStrands o γ₀ γ₀' b) ↔
      ∃ L L', γ.toProperLink.IsIsotopic L ∧ γ'.toProperLink.IsIsotopic L' ∧
        L'.ReplacesBraid o.toOther w L := by
  constructor
  · rintro ⟨γ₀, γ₀', e, e', h⟩
    rcases eq_or_ne n 0 with rfl | hn
    · have : Nonempty M := ⟨h.choose 0⟩
      have hiso := (e.trans ((replacesStrands_iff.1 h).isRelatedByBraid.equivalent_of_zero.trans
        e'.symm)).isIsotopic_toProperLink
      obtain ⟨ι, hι, hdis⟩ := Canon.BraidWord.exists_box_disjoint o.toOther γ.toProperLink 0
      refine ⟨γ.toProperLink, γ.toProperLink, .refl _, .symm _ _ hiso, ι, hι, ?_, ?_,
        Canon.BraidWord.agreeOutside_of_eq ((Canon.BraidWord.isCompact_box 0).image
          hι.1.continuous).isClosed (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ => ⟨rfl, rfl⟩⟩
      all_goals
        rw [hdis.inter_eq]
        simp [Canon.BraidWord.geometricBraid]
    · obtain ⟨L', hL', h⟩ := exists_replacesBraid hn hw h
      exact ⟨_, L', e.isIsotopic_toProperLink, .trans _ _ _ e'.isIsotopic_toProperLink hL', h⟩
  · rintro ⟨L, L', hL, hL', h⟩
    have hperm : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1 := by
      rw [← Braid.groupEquiv_mk, Braid.toPerm_groupEquiv, hw]
      exact MonoidHom.mem_ker.1 b.2
    obtain ⟨e, hpos, hS, hrel⟩ := Canon.BraidWord.exists_straight_box hperm h
    have hQ := Canon.BraidWord.isStrands_strand_of_toPerm hperm
    have hL'' := Relation.EqvGen.trans _ _ _ hL' (.symm _ _ (hrel hQ))
    exact ⟨γ.ofProperLink L fun i b => Link.arc_fromEnd_of_isIsotopic hL i b,
      γ'.ofProperLink _ fun i b => Link.arc_fromEnd_of_isIsotopic hL'' i b,
      Link.equivalent_iff_isIsotopic.2
        (.trans _ _ _ hL (.symm _ _ (Link.isIsotopic_toProperLink_ofProperLink γ L _))),
      Link.equivalent_iff_isIsotopic.2
        (.trans _ _ _ hL'' (.symm _ _ (Link.isIsotopic_toProperLink_ofProperLink γ' _ _))),
      replacesStrands_relinkLink hpos hS hw hQ _ _⟩

end Published2.Links.Clasper
