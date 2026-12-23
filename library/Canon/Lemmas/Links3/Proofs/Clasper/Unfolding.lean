import Canon.Lemmas.Links3.Proofs.Clasper.SingularLink
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Separation

/-!
# Unfoldings and resolutions of singular links

An unfolding of a singular link with `k` double points is a smooth family of curves over `ℝ ^ k` in
which the `l`-th double point is present exactly where the `l`-th coordinate vanishes. Its members
with no vanishing coordinate are the resolutions of the singular link in the sense of the proofs.

## Main definitions and results

* `Published3.Links.IsUnfolded`: unfoldings, without an orientation.
* `Published3.Links.IsUnfolded.isResolution`: their links are resolutions.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Clasper (CurveParam SameParam velocity drift)
open Canon (ComponentParam SingularProperLink ProperLink ManifoldOrientation IsPositiveFrame
  curveVelocity)

/-- For a given orientation of a three-dimensional space one alternating form has, up to a sign, the
positive frames of the orientation and of its opposite as the frames with positive value. -/
theorem exists_signed_frame_functional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (h : finrank ℝ E = 3) :
    ∃ g : E [⋀^Fin 3]→ₗ[ℝ] ℝ, g ≠ 0 ∧ ∀ (ε : ℤˣ) (u v w : E),
      IsPositiveFrame (if ε = 1 then o else -o) (![u, v, w] ∘ Fin.cast h) ↔
        0 < ((ε : ℤ) : ℝ) * g ![u, v, w] := by
  obtain ⟨g, hg0, hg⟩ := Canon.exists_frame_functional o h
  refine ⟨g, hg0, fun ε u v w => ?_⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [hg]
  · have h1 : IsPositiveFrame (-o) (![u, v, w] ∘ Fin.cast h) ↔
        IsPositiveFrame o (![u, v, -w] ∘ Fin.cast h) :=
      ⟨fun h' => neg_neg o ▸ h'.neg_neg_third, fun h' => by simpa using h'.neg_neg_third⟩
    have h2 := Canon.alternating_three_combo g u v w w (-1) 0
    rw [zero_smul, add_zero, zero_mul, add_zero, neg_one_smul] at h2
    rw [if_neg (by decide), h1, hg, h2]
    simp

/-- A form on three vectors is multilinear. -/
theorem alternating_smul_three {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E [⋀^Fin 3]→ₗ[ℝ] ℝ)
    (r s t : ℝ) (u v w : E) : g ![r • u, s • v, t • w] = r * s * t * g ![u, v, w] := by
  have h := g.toMultilinearMap.map_smul_univ ![r, s, t] ![u, v, w]
  rw [Fin.prod_univ_three] at h
  refine Eq.trans (congrArg g (funext fun i => ?_)) h
  fin_cases i <;> rfl

/-- A form on three vectors changes its sign when the first two are exchanged. -/
theorem neg_swap_three {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E [⋀^Fin 3]→ₗ[ℝ] ℝ)
    (u v w : E) : -g ![u, v, w] = g ![v, u, w] := by
  rw [← g.map_swap (v := ![u, v, w]) (show (0 : Fin 3) ≠ 1 by decide)]
  refine congrArg g (funext fun i => ?_)
  fin_cases i <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {c a k : ℕ}

/-- The velocity of the image of a curve in a vector space is a derivative of the map. -/
theorem mfderiv_comp_curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → M}
    {l : ℝ → V} {t : ℝ} {p w : V} (hp : l t = p) (hg : MDifferentiableAt 𝓘(ℝ, V) J g p)
    (hl : HasDerivAt l w t) :
    (mfderiv 𝓘(ℝ, ℝ) J (fun s => g (l s)) t (1 : ℝ) : E) = (mfderiv 𝓘(ℝ, V) J g p w : E) := by
  subst hp
  have h := mfderiv_comp t hg hl.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h
  have hw : (fderiv ℝ l t (1 : ℝ) : V) = w := by rw [fderiv_apply_one_eq_deriv, hl.deriv]
  exact (congrArg (fun A => A (1 : ℝ)) h).trans
    (congrArg (fun v : V => (mfderiv 𝓘(ℝ, V) J g (l t) v : E)) hw)

/-- The family `F` of circles and arcs unfolds the singular link `S` with the double points `A l`,
`B l`: these are the clauses of the official unfoldings that do not use the orientation. -/
structure IsUnfolded (S : SingularProperLink J M c a) (F : (Fin k → ℝ) → CurveParam a c → M)
    (A B : Fin k → CurveParam a c) : Prop where
  arc_contMDiff : ∀ i : Fin a, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod (𝓡∂ 1)) J ∞
    fun p : (Fin k → ℝ) × Icc (0 : ℝ) 1 => F p.1 (Sum.inl (i, p.2))
  circle_contMDiff : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) J ∞
    fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2))
  centre : SameCurves (F 0) S.circle S.arc
  velocity_ne_zero : ∀ u x, velocity J (F u) x ≠ 0
  isProper : ∀ u, Clasper.IsProper J (F u)
  ends : ∀ u (i : Fin a), F u (Sum.inl (i, 0)) = F 0 (Sum.inl (i, 0)) ∧
    F u (Sum.inl (i, 1)) = F 0 (Sum.inl (i, 1))
  eq_iff : ∀ u x y, F u x = F u y ↔ SameParam x y ∨ ∃ l, u l = 0 ∧
    ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l)))

namespace IsUnfolded

variable {S : SingularProperLink J M c a} {F : (Fin k → ℝ) → CurveParam a c → M}
  {A B : Fin k → CurveParam a c}

/-- A point of the curves depends smoothly on the parameter of the family. -/
theorem contMDiff_apply (h : IsUnfolded S F A B) (x : CurveParam a c) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) J ∞ fun u => F u x := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · exact (h.arc_contMDiff i).comp (contMDiff_id.prodMk contMDiff_const)
  · exact (h.circle_contMDiff j).comp (contMDiff_id.prodMk contMDiff_const)

/-- The derivative of the position of a point of the curves in the parameter of the family. -/
def motion (J : ModelWithCorners ℝ E H) (F : (Fin k → ℝ) → CurveParam a c → M)
    (x : CurveParam a c) : (Fin k → ℝ) →L[ℝ] E :=
  mfderiv 𝓘(ℝ, Fin k → ℝ) J (fun u => F u x) 0

/-- The velocity of a point along a line of parameters is the derivative in that direction. -/
theorem curveVelocity_line (h : IsUnfolded S F A B) (x : CurveParam a c) (w : Fin k → ℝ) :
    (curveVelocity J (fun s : ℝ => F (s • w) x) 0 : E) = motion J F x w := by
  refine mfderiv_comp_curve (zero_smul ℝ w) ((h.contMDiff_apply x).mdifferentiableAt (by simp)) ?_
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const w

/-- The drift of a point is the derivative in the direction of a coordinate. -/
theorem drift_eq (h : IsUnfolded S F A B) (x : CurveParam a c) (l : Fin k) :
    drift J F 0 l x = motion J F x (Pi.single l 1) :=
  mfderiv_comp_curve (update_eq_self l 0) ((h.contMDiff_apply x).mdifferentiableAt (by simp))
    (hasDerivAt_update (0 : Fin k → ℝ) l _)

/-- Only the coordinate of a double point moves its two branches apart. -/
theorem motion_sub (h : IsUnfolded S F A B) (l : Fin k) (w : Fin k → ℝ) :
    motion J F (A l) w - motion J F (B l) w =
      w l • (drift J F 0 l (A l) - drift J F 0 l (B l)) := by
  have h0 : ∀ v : Fin k → ℝ, v l = 0 → motion J F (A l) v = motion J F (B l) v := fun v hv => by
    have e : (fun s : ℝ => F (s • v) (A l)) = fun s => F (s • v) (B l) := funext fun s =>
      (h.eq_iff _ _ _).2 (Or.inr ⟨l, by simp [hv], Or.inl ⟨.refl _, .refl _⟩⟩)
    rw [← h.curveVelocity_line, ← h.curveVelocity_line]
    exact congrArg (fun γ => (curveVelocity J γ 0 : E)) e
  have h1 := h0 (w - w l • Pi.single l 1) (by simp)
  rw [map_sub, map_sub, map_smul, map_smul] at h1
  rw [h.drift_eq, h.drift_eq, smul_sub, ← sub_eq_zero, ← sub_eq_zero.2 h1]
  abel

variable [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] {o : ManifoldOrientation J M}

/-- Away from the walls the members of an unfolding are links. -/
theorem isProperLinkFamily (hJ : HasBoundaryFunctions J M) (h : IsUnfolded S F A B)
    {w : Fin k → ℝ} (hw : ∀ l, w l ≠ 0) {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}
    (hL : SameCurves (F w) circle arc) : Canon.IsProperLinkFamily J circle arc := by
  refine Canon.isProperLinkFamily_of_forall_isSame ((hL.isProperImmersionFamily_iff hJ).2
    ⟨fun x y hxy => (h.eq_iff w x y).2 (Or.inl hxy),
      fun i => (h.arc_contMDiff i).comp (contMDiff_const.prodMk contMDiff_id),
      fun j => (h.circle_contMDiff j).comp (contMDiff_const.prodMk contMDiff_id),
      h.velocity_ne_zero w, h.isProper w⟩) fun p q hp hq hpq => ?_
  obtain ⟨x, rfl⟩ := exists_componentParam_eq hp
  obtain ⟨y, rfl⟩ := exists_componentParam_eq hq
  rw [hL.point_eq, hL.point_eq, h.eq_iff] at hpq
  exact isSame_componentParam.2 (hpq.resolve_right fun ⟨l, hl, _⟩ => hw l hl)

/-- **Resolutions.** The links of an unfolding are resolutions of the singular link in its centre:
the sign of a crossing is that of the coordinate, up to a sign that the centre determines. -/
theorem isResolution (hJ : HasBoundaryFunctions J M) (h : IsUnfolded S F A B) {σ : Fin k → ℤˣ}
    (hσ : ∀ l, ∃ hd : finrank ℝ E = 3,
      IsPositiveFrame (if σ l = 1 then o.orient (F 0 (A l)) else -o.orient (F 0 (A l)))
        (![velocity J (F 0) (A l), velocity J (F 0) (B l),
          drift J F 0 l (A l) - drift J F 0 l (B l)] ∘ Fin.cast hd))
    {w : Fin k → ℝ} (hw : ∀ l, w l ≠ 0) {L : ProperLink J M c a}
    (hL : SameCurves (F w) L.circle L.arc) {ε : S.doublePoints → ℤˣ}
    (hε : ∀ l (x : S.doublePoints), F 0 (A l) = x → ε x = if 0 < w l then σ l else -σ l) :
    S.IsResolution o ε L.type := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsame : ∀ u x y, SameParam x y → F u x = F u y := fun u x y hxy =>
    (h.eq_iff u x y).2 (Or.inl hxy)
  have hC : ∀ u j, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s : ℝ => F u (Sum.inr (j, s)) := fun u j =>
    (h.circle_contMDiff j).comp (contMDiff_const.prodMk contMDiff_id)
  set Φ : Fin c → ℝ × ℝ → M := fun j q => F (q.1 • w) (Sum.inr (j, 2 * Real.pi * q.2)) with hΦ
  set Ψ : Fin a → ℝ × ℝ → M := fun i q =>
    F (q.1 • w) (Sum.inl (i, projIcc 0 1 zero_le_one q.2)) with hΨ
  have hcurves : ∀ u : ℝ, SameCurves (F (u • w)) (fun j t => Φ j (u, t)) fun i t => Ψ i (u, t) :=
    fun u => ⟨fun j t => rfl, fun i t => by simp [hΨ]⟩
  have hshift : ∀ x : CurveParam a c, (componentParam x).shift J Φ Ψ = motion J F x w := by
    intro x
    rw [← h.curveVelocity_line]
    refine congrArg (fun γ => (curveVelocity J γ 0 : E)) (funext fun u => ?_)
    refine Eq.trans ?_ ((hcurves u).point_eq x)
    rcases x with ⟨i, t⟩ | ⟨j, s⟩ <;> rfl
  refine ⟨Φ, Ψ, ⟨fun j => ?_, fun i => ?_, fun j t => ?_, fun i t ht => ?_, fun i u _ => ?_,
    fun u hu => ?_, fun x p q hp hq ep eq hne => ?_⟩, L, fun j t => ?_, fun i t ht => ?_, rfl⟩
  · exact (h.circle_contMDiff j).comp ((contDiff_fst.smul contDiff_const).contMDiff.prodMk
      (contDiff_const.mul contDiff_snd).contMDiff)
  · exact (h.arc_contMDiff i).comp_contMDiffOn
      ((contDiff_fst.smul contDiff_const).contMDiff.contMDiffOn.prodMk
        (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))
  · simp only [hΦ, zero_smul]
    exact (h.centre.1 j t).symm
  · simp only [hΨ, zero_smul]
    rw [projIcc_of_mem _ ht]
    exact (h.centre.2 i ⟨t, ht⟩).symm
  · have h0 := h.centre.2 i 0
    have h1 := h.centre.2 i 1
    simp only [hΨ, projIcc_left, projIcc_right]
    exact ⟨(h.ends _ i).1.trans h0.symm, (h.ends _ i).2.trans h1.symm⟩
  · exact h.isProperLinkFamily hJ (fun l => mul_ne_zero hu.1.ne' (hw l)) (hcurves u)
  · obtain ⟨p, rfl⟩ := exists_componentParam_eq hp
    obtain ⟨q, rfl⟩ := exists_componentParam_eq hq
    rw [h.centre.point_eq] at ep eq
    obtain ⟨l, -, hl⟩ := ((h.eq_iff 0 p q).1 (ep.trans eq.symm)).resolve_left
      (mt isSame_componentParam.2 hne)
    have hx : F 0 (A l) = x := by
      rcases hl with hl | hl
      · exact (hsame 0 _ _ hl.1).symm.trans ep
      · exact (hsame 0 _ _ hl.2).symm.trans eq
    obtain ⟨hd, hσl⟩ := hσ l
    rw [hx] at hσl
    refine ⟨hd, ?_⟩
    obtain ⟨g, -, hg⟩ := exists_signed_frame_functional (o.orient (x : M)) hd
    obtain ⟨r, hr, er⟩ := h.centre.exists_velocity_eq (J := J) (hC 0) p
    obtain ⟨s, hs, es⟩ := h.centre.exists_velocity_eq (J := J) (hC 0) q
    have hv : ∀ {x y}, SameParam x y → velocity J (F 0) x = velocity J (F 0) y := fun hxy =>
      Clasper.velocity_eq_of_sameParam (hsame 0) (hC 0) hxy
    have hm : ∀ {x y}, SameParam x y → motion J F x w = motion J F y w := fun {x y} hxy => by
      rw [← h.curveVelocity_line, ← h.curveVelocity_line]
      exact congrArg (fun γ => (curveVelocity J γ 0 : E)) (funext fun u => hsame _ _ _ hxy)
    rw [hg] at hσl
    have key : g ![r • velocity J (F 0) p, s • velocity J (F 0) q,
        motion J F p w - motion J F q w] = r * s * w l * g ![velocity J (F 0) (A l),
          velocity J (F 0) (B l), drift J F 0 l (A l) - drift J F 0 l (B l)] := by
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hv h1, hv h2, hm h1, hm h2, h.motion_sub, alternating_smul_three]
      · rw [hv h1, hv h2, hm h1, hm h2, ← neg_sub, h.motion_sub, ← neg_smul,
          alternating_smul_three, ← neg_swap_three]
        ring
    rw [hg, hshift, hshift, er, es, key, hε l x hx]
    have hrs := mul_pos hr hs
    split_ifs with hwl
    · have := mul_pos (mul_pos hrs hwl) hσl
      linarith
    · have := mul_pos (mul_pos hrs (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hwl) (hw l)))) hσl
      push_cast
      linarith
  · simp only [hΦ, one_smul]
    exact hL.1 j t
  · simp only [hΨ, one_smul]
    rw [projIcc_of_mem _ ht]
    exact hL.2 i ⟨t, ht⟩

end IsUnfolded

end Published3.Links
