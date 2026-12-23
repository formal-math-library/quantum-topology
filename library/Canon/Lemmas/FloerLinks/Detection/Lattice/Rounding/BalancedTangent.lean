/-
Lemmas only: a tangent to a new sector that keeps the balance on the side of its added faces.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSplit
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Balance
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SplitShares

/-!
# Balanced tangents

Let a new sector be the old one times a pattern on the other axes, with added faces of one sign.
A climb of the old sector that keeps its balance, taken against a large multiple of the indicator,
and a climb of the pattern taken with it keep the new indicator and do not lower the balance of
the new signs.

## Main results

* `FloerLinks.Lattice.fderiv_eq_zero_of_flat`: flat axes move no share.
* `FloerLinks.Lattice.shares_eq_of_sectorFun_eq`: the shares where no added face is weighted.
* `FloerLinks.Lattice.exists_balanced_tangent`: the tangent.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

variable {sheets sheets' : Set Square} {neg neg' : Square → Bool} {v : Vertex} {o : Octant}
  {p : ℝ × ℝ × ℝ}

/-- **Flat axes move no share.** -/
theorem fderiv_eq_zero_of_flat (hac : IsAcuteAt sheets v) {P : Plane → Prop}
    (hflat : ∀ q, P q → ∃ A B, IsPlanarAt sheets neg v o A B q) {z : ℝ × ℝ × ℝ}
    (hz : ∀ q, ¬P q → pointCoord q z = 0) :
    fderiv ℝ (sectorFun sheets v o) p z = 0 ∧ fderiv ℝ (signShare sheets neg v o) p z = 0 ∧
      fderiv ℝ (faceShare sheets v o) p z = 0 := by
  let part : Plane → ℝ × ℝ × ℝ := fun q => ofCoord fun r => if r = q then pointCoord r z else 0
  have hone : ∀ q, fderiv ℝ (sectorFun sheets v o) p (part q) = 0 ∧
      fderiv ℝ (signShare sheets neg v o) p (part q) = 0 ∧
      fderiv ℝ (faceShare sheets v o) p (part q) = 0 := fun q => by
    by_cases hq : P q
    · obtain ⟨A, B, h⟩ := hflat q hq
      obtain ⟨M⟩ := h.exists_planeModel hac
      rw [M.fderiv_sectorFun, M.fderiv_signShare, M.fderiv_faceShare]
      simp [part, h.neA, h.neB, planeShareRate]
    · have : part q = 0 := ext_pointCoord fun r => by
        simp only [part, pointCoord_ofCoord]
        split_ifs with h
        · subst h; rw [hz _ hq]; cases r <;> rfl
        · cases r <;> rfl
      simp [this]
  have hsum : z = part .xy + part .xz + part .yz := by
    obtain ⟨a, b, c⟩ := z
    simp [part, ofCoord, pointCoord]
  rw [hsum]
  simp only [map_add, (hone _).1, (hone _).2.1, (hone _).2.2, add_zero, and_self]

/-- The share of all faces changes at most twice as fast as the indicator on each axis of a
planar sector. -/
theorem IsPlanarAt.abs_fderiv_faceShare_le {A B C : Plane} (h : IsPlanarAt sheets neg v o A B C)
    (hac : IsAcuteAt sheets v) {w : ℝ × ℝ × ℝ} (hw : ∀ r, r ≠ A → pointCoord r w = 0) :
    |fderiv ℝ (faceShare sheets v o) p w| ≤ 2 * |fderiv ℝ (sectorFun sheets v o) p w| := by
  obtain ⟨M⟩ := h.exists_planeModel hac
  rw [M.fderiv_faceShare, M.fderiv_sectorFun, hw B h.ne.symm]
  simp only [planeShareRate, mul_zero, add_zero]
  rcases eq_or_ne (deriv step (pointCoord A p - normalCoord A v)) 0 with h0 | h0
  · simp [h0]
  rw [abs_mul, abs_mul (planeFunDX M.sector _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact le_trans (abs_planeShareDX_le M.isUp (σ := fun _ _ => 1) (τ := fun _ _ => 1)
    (fun _ _ => by simp) (fun _ _ => by simp) (axisShare_mem _ _ _ _) (axisShare_mem _ _ _ _)
    (fun _ _ => ⟨1, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (axisShare_mem_Ioo_of_deriv_ne_zero h0)) (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)

/-- **The shares of a new sector with added faces of one sign.** -/
theorem shares_eq_projected (hac : IsAcuteAt sheets v) (hac' : IsAcuteAt sheets' v)
    (hsub : sheets ⊆ sheets') {R : Plane → Prop}
    (hold : ∀ r, IsReached sheets v o r → R r)
    (hkey : ∀ a b, SameSector sheets' v o a → SameSector sheets v o b →
      (∀ r, ¬R r → b.side r = a.side r) → SameSector sheets' v o b)
    (hu : ∀ a b r, SameSector sheets v o a → IsExposed sheets v a r →
      (∀ s, R s → b.side s = a.side s) →
        faceUnit sheets neg v b r = faceUnit sheets neg v a r)
    (hsame : ∀ a r, SameSector sheets' v o a → IsExposed sheets v a r →
      faceUnit sheets' neg' v a r = faceUnit sheets neg v a r)
    {σ : ℝ}
    (hadd : ∀ a r, SameSector sheets' v o a → IsExposed sheets' v a r →
      ¬IsExposed sheets v a r → ¬R r ∧ faceUnit sheets' neg' v a r = σ)
    (x : ℝ × ℝ × ℝ) :
    let S'' := projectedSheets R sheets' v o
    sectorFun sheets' v o x = sectorFun sheets v o x * sectorFun S'' v o x ∧
    faceShare sheets' v o x = sectorFun S'' v o x * faceShare sheets v o x +
      sectorFun sheets v o x * faceShare S'' v o x ∧
    signShare sheets' neg' v o x = sectorFun S'' v o x * signShare sheets neg v o x +
      σ * (sectorFun sheets v o x * faceShare S'' v o x) := by
  classical
  refine ⟨sectorFun_eq_mul_projected hac' hsub hold hkey, ?_,
    sum_faces_eq_projected (u := faceUnit sheets neg v) (u' := faceUnit sheets' neg' v)
      hac' hsub hold hkey hac hu hsame hadd⟩
  have h := sum_faces_eq_projected (u := fun _ _ => 1) (u' := fun _ _ => 1) (σ := 1) (p := x)
    hac' hsub hold hkey hac (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    fun a r ha he hne => ⟨(hadd a r ha he hne).1, rfl⟩
  simpa [faceShare] using h

/-- Where a sector is full no face of it counts. -/
theorem faceShare_eq_zero_of_eq_one (hac : IsAcuteAt sheets v) (h : sectorFun sheets v o p = 1) :
    faceShare sheets v o p = 0 := by
  refine sum_eq_zero fun ⟨a, r⟩ hf => by_contra fun hne => ?_
  obtain ⟨ha, he⟩ := mem_sectorFaces.1 hf
  have hout : ¬SameSector sheets v o (a.flip r) := fun hs =>
    (hac.sameSector_flip_iff (o := a) (p := r)).1 (ha.symm.trans hs) he
  have := sectorFun_add_octantWeight_le (p := p) hout
  linarith [(faceWeight_ne_zero_iff.1 hne).2]

/-- **Where a new sector weighs as much as the old one it has the shares of the old one**, with
their differentials. -/
theorem shares_eq_of_sectorFun_eq (hac : IsAcuteAt sheets v) (hac' : IsAcuteAt sheets' v)
    (hsub : sheets ⊆ sheets') {R : Plane → Prop}
    (hold : ∀ r, IsReached sheets v o r → R r)
    (hkey : ∀ a b, SameSector sheets' v o a → SameSector sheets v o b →
      (∀ r, ¬R r → b.side r = a.side r) → SameSector sheets' v o b)
    (hu : ∀ a b r, SameSector sheets v o a → IsExposed sheets v a r →
      (∀ s, R s → b.side s = a.side s) →
        faceUnit sheets neg v b r = faceUnit sheets neg v a r)
    (hsame : ∀ a r, SameSector sheets' v o a → IsExposed sheets v a r →
      faceUnit sheets' neg' v a r = faceUnit sheets neg v a r)
    {σ : ℝ}
    (hadd : ∀ a r, SameSector sheets' v o a → IsExposed sheets' v a r →
      ¬IsExposed sheets v a r → ¬R r ∧ faceUnit sheets' neg' v a r = σ)
    (h₀ : 0 < sectorFun sheets v o p)
    (heq : sectorFun sheets' v o p = sectorFun sheets v o p) :
    faceShare sheets' v o p = faceShare sheets v o p ∧
    fderiv ℝ (faceShare sheets' v o) p = fderiv ℝ (faceShare sheets v o) p ∧
    signShare sheets' neg' v o p = signShare sheets neg v o p ∧
    fderiv ℝ (signShare sheets' neg' v o) p = fderiv ℝ (signShare sheets neg v o) p := by
  set S'' := projectedSheets R sheets' v o
  have hid := shares_eq_projected hac hac' hsub hold hkey hu hsame hadd
  have hΨ : sectorFun S'' v o p = 1 :=
    mul_left_cancel₀ h₀.ne' (by rw [← (hid p).1, heq, mul_one])
  have hA : faceShare S'' v o p = 0 :=
    faceShare_eq_zero_of_eq_one (isAcuteAt_projected hac') hΨ
  have hdΨ : fderiv ℝ (sectorFun S'' v o) p = 0 :=
    IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun x => hΨ ▸ sectorFun_le_one x)
  have hdA : fderiv ℝ (faceShare S'' v o) p = 0 :=
    IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun x =>
      hA.trans_le (sum_nonneg fun _ _ => faceWeight_nonneg))
  have hdiff : ∀ {F : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ F → HasFDerivAt F (fderiv ℝ F p) p :=
    fun hF => (hF.differentiable (by simp) p).hasFDerivAt
  have dU := hdiff (contDiff_sectorFun (sheets := sheets) (v := v) (o := o))
  have dΨ := hdiff (contDiff_sectorFun (sheets := S'') (v := v) (o := o))
  have dA := hdiff (contDiff_faceShare (sheets := S'') (v := v) (o := o))
  have hE : HasFDerivAt (fun x => sectorFun S'' v o x * faceShare sheets v o x +
      sectorFun sheets v o x * faceShare S'' v o x) _ p :=
    (dΨ.mul (hdiff (contDiff_faceShare (sheets := sheets) (v := v) (o := o)))).add (dU.mul dA)
  have hT : HasFDerivAt (fun x => sectorFun S'' v o x * signShare sheets neg v o x +
      σ * (sectorFun sheets v o x * faceShare S'' v o x)) _ p :=
    (dΨ.mul (hdiff (contDiff_signShare (sheets := sheets) (neg := neg) (v := v) (o := o)))).add
      ((dU.mul dA).const_mul σ)
  refine ⟨by simp [(hid p).2.1, S'', hΨ, hA], ?_, by simp [(hid p).2.2, S'', hΨ, hA], ?_⟩
  · rw [show faceShare sheets' v o = fun x => sectorFun S'' v o x * faceShare sheets v o x +
      sectorFun sheets v o x * faceShare S'' v o x from funext fun x => (hid x).2.1, hE.fderiv]
    simp [hΨ, hA, hdΨ, hdA]
  · rw [show signShare sheets' neg' v o = fun x => sectorFun S'' v o x *
      signShare sheets neg v o x + σ * (sectorFun sheets v o x * faceShare S'' v o x) from
      funext fun x => (hid x).2.2, hT.fderiv]
    simp [hΨ, hA, hdΨ, hdA]

/-- **The balanced tangent.** -/
theorem exists_balanced_tangent (hac : IsAcuteAt sheets v) (hac' : IsAcuteAt sheets' v)
    (hsub : sheets ⊆ sheets') {R : Plane → Prop} {C : Plane} (hC : ¬R C)
    (hold : ∀ r, IsReached sheets v o r → R r)
    (hkey : ∀ a b, SameSector sheets' v o a → SameSector sheets v o b →
      (∀ r, ¬R r → b.side r = a.side r) → SameSector sheets' v o b)
    (hu : ∀ a b r, SameSector sheets v o a → IsExposed sheets v a r →
      (∀ s, R s → b.side s = a.side s) →
        faceUnit sheets neg v b r = faceUnit sheets neg v a r)
    (hsame : ∀ a r, SameSector sheets' v o a → IsExposed sheets v a r →
      faceUnit sheets' neg' v a r = faceUnit sheets neg v a r)
    {σ lam : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσlam : σ * lam < 0)
    (hadd : ∀ a r, SameSector sheets' v o a → IsExposed sheets' v a r →
      ¬IsExposed sheets v a r → ¬R r ∧ faceUnit sheets' neg' v a r = σ)
    (h₀ : 0 < sectorFun sheets' v o p) (h₁ : sectorFun sheets v o p < 1)
    (hlt : sectorFun sheets' v o p < sectorFun sheets v o p) :
    ∃ e : ℝ × ℝ × ℝ,
      (∀ r, ¬|pointCoord r p - normalCoord r v| < 1 / 4 → pointCoord r e = 0) ∧
      fderiv ℝ (sectorFun sheets' v o) p e = 0 ∧
      lam * fderiv ℝ (sectorFun sheets v o) p e < 0 ∧
      |fderiv ℝ (signShare sheets neg v o) p e| ≤
        2 * |fderiv ℝ (sectorFun sheets v o) p e| ∧
      0 ≤ faceShare sheets' v o p * fderiv ℝ (signShare sheets' neg' v o) p e -
        signShare sheets' neg' v o p * fderiv ℝ (faceShare sheets' v o) p e := by
  classical
  -- the planes
  have hplane : ∀ q, ¬R q → ∀ A B, A ≠ B → A ≠ q → B ≠ q →
      IsPlanarAt sheets neg v o A B q := fun q hq A B h₁ h₂ h₃ =>
    ⟨h₁, h₂, h₃, fun a ha he => hq (hold q ⟨a, ha, he⟩), fun a r ha he => by
      have hs : ∀ s, R s → (a.flip q).side s = a.side s := fun s hs =>
        a.side_flip_of_ne fun e => hq (e ▸ hs)
      have h := hu a (a.flip q) r ha he hs
      by_cases g₁ : IsNegFace sheets neg v (a.flip q) r <;>
        by_cases g₂ : IsNegFace sheets neg v a r <;> simp [faceUnit, g₁, g₂] at h ⊢
      all_goals norm_num at h⟩
  have hother : ∀ q : Plane, ∃ A B, A ≠ B ∧ A ≠ q ∧ B ≠ q := fun q => by
    obtain ⟨A, hA⟩ := exists_plane_ne q q
    obtain ⟨B, hB⟩ := exists_plane_ne q A
    exact ⟨A, B, hB.2, hA.1.symm, hB.1.symm⟩
  obtain ⟨b₀, q₀, hb₀, hq₀, -, -⟩ := exists_weighted_exit (h₀.trans hlt) h₁
  have hD : R q₀ := hold q₀ ⟨b₀, hb₀, hq₀⟩
  set S'' := projectedSheets R sheets' v o
  let none : Square → Bool := fun _ => false
  have hplane' : ∀ q, R q → ∀ A B, A ≠ B → A ≠ q → B ≠ q →
      IsPlanarAt S'' none v o A B q := fun q hq A B h₁ h₂ h₃ =>
    ⟨h₁, h₂, h₃, fun a _ he => (isExposed_projected.1 he).1 hq, fun a r _ he => by
      obtain ⟨hr, he'⟩ := isExposed_projected.1 he
      have hrq : r ≠ q := fun e => hr (e ▸ hq)
      have he'' : IsExposed S'' v (a.flip q) r :=
        isExposed_projected.2 ⟨hr, by rwa [axisMerge_flip, if_pos hq]⟩
      simp [IsNegFace, none, he, he'', a.side_flip_of_ne hrq]⟩
  obtain ⟨A, B, hAB, hAC, hBC⟩ := hother C
  obtain ⟨A', B', hAB', hAD, hBD⟩ := hother q₀
  have hac'' : IsAcuteAt S'' v := isAcuteAt_projected hac'
  have hflat : ∀ q, ¬R q → ∃ A B, IsPlanarAt sheets neg v o A B q := fun q hq => by
    obtain ⟨A, B, h₁, h₂, h₃⟩ := hother q
    exact ⟨A, B, hplane q hq A B h₁ h₂ h₃⟩
  have hflat' : ∀ q, R q → ∃ A B, IsPlanarAt S'' none v o A B q := fun q hq => by
    obtain ⟨A, B, h₁, h₂, h₃⟩ := hother q
    exact ⟨A, B, hplane' q hq A B h₁ h₂ h₃⟩
  -- the values
  have hid := shares_eq_projected hac hac' hsub hold hkey hu hsame hadd
  have hU' := fun x => (hid x).1
  have hE' := fun x => (hid x).2.1
  have hT' := fun x => (hid x).2.2
  set U := sectorFun sheets v o p
  set Ψ := sectorFun S'' v o p
  set E := faceShare sheets v o p
  set T := signShare sheets neg v o p
  set A₀ := faceShare S'' v o p
  have hU₀ : 0 < U := h₀.trans hlt
  have hΨ₀ : 0 < Ψ := pos_of_mul_pos_right (hU' p ▸ h₀) hU₀.le
  have hΨ₁ : Ψ < 1 := by
    by_contra! h
    have h' := hU' p
    nlinarith [mul_le_mul_of_nonneg_left h hU₀.le]
  have hE₀ : 0 < E := faceShare_pos hU₀ h₁
  -- the climbs, each on its own axes
  obtain ⟨e₀, he₀, -, he₀U, he₀T, he₀E, he₀b⟩ :=
    (hplane C hC A B hAB hAC hBC).exists_balanced_climb hac hU₀ h₁
  obtain ⟨f₀, hf₀, -, hf₀U, -, hf₀E, -⟩ :=
    (hplane' q₀ hD A' B' hAB' hAD hBD).exists_balanced_climb hac'' hΨ₀ hΨ₁
  let e : ℝ × ℝ × ℝ := ofCoord fun r => if R r then pointCoord r e₀ else 0
  let f : ℝ × ℝ × ℝ := ofCoord fun r => if R r then 0 else pointCoord r f₀
  have he : fderiv ℝ (sectorFun sheets v o) p e = fderiv ℝ (sectorFun sheets v o) p e₀ ∧
      fderiv ℝ (signShare sheets neg v o) p e = fderiv ℝ (signShare sheets neg v o) p e₀ ∧
      fderiv ℝ (faceShare sheets v o) p e = fderiv ℝ (faceShare sheets v o) p e₀ := by
    have h := fderiv_eq_zero_of_flat (p := p) hac hflat (z := e - e₀) fun q hq => by
      rw [show pointCoord q (e - e₀) = pointCoord q e - pointCoord q e₀ by cases q <;> rfl]
      simp only [e, pointCoord_ofCoord, if_pos (not_not.1 hq), sub_self]
    simpa only [map_sub, sub_eq_zero] using h
  have hf : fderiv ℝ (sectorFun S'' v o) p f = fderiv ℝ (sectorFun S'' v o) p f₀ ∧
      fderiv ℝ (faceShare S'' v o) p f = fderiv ℝ (faceShare S'' v o) p f₀ := by
    have h := fderiv_eq_zero_of_flat (p := p) hac'' hflat' (z := f - f₀) fun q hq => by
      rw [show pointCoord q (f - f₀) = pointCoord q f - pointCoord q f₀ by cases q <;> rfl]
      simp only [f, pointCoord_ofCoord, if_neg hq, sub_self]
    exact ⟨by simpa only [map_sub, sub_eq_zero] using h.1,
      by simpa only [map_sub, sub_eq_zero] using h.2.2⟩
  have hez := fderiv_eq_zero_of_flat (p := p) hac'' hflat' (z := e) fun q hq => by
    simp [e, hq]
  have hfz := fderiv_eq_zero_of_flat (p := p) hac hflat (z := f) fun q hq => by
    simp [f, not_not.1 hq]
  set a := fderiv ℝ (sectorFun sheets v o) p e₀
  set b := fderiv ℝ (sectorFun S'' v o) p f₀
  set dE := fderiv ℝ (faceShare sheets v o) p e₀
  set dT := fderiv ℝ (signShare sheets neg v o) p e₀
  set dA := fderiv ℝ (faceShare S'' v o) p f₀
  -- the sign share is bounded along the old climb
  have hdE : |dE| ≤ 2 * a := he₀b _ 2 fun r z hr hz => by
    obtain ⟨B₁, hB₁⟩ := exists_plane_ne r C
    exact (hplane C hC r B₁ hB₁.1 hr hB₁.2.symm).abs_fderiv_faceShare_le hac hz
  have hdT : |dT| ≤ 2 * a := by
    have h : E * |dT| ≤ E * (2 * a) := by
      rw [← abs_of_pos hE₀, ← abs_mul, abs_of_pos hE₀, show E * dT = T * dE by linarith [he₀T],
        abs_mul]
      exact mul_le_mul abs_signShare_le_faceShare hdE (abs_nonneg _) hE₀.le
    exact le_of_mul_le_mul_left h hE₀
  -- the tangent
  set w : ℝ × ℝ × ℝ := (-lam * (U * b)) • e + (lam * (Ψ * a)) • f
  have hwU : fderiv ℝ (sectorFun sheets v o) p w = -lam * (U * b) * a := by
    rw [map_add, map_smul, map_smul, he.1, hfz.1, smul_zero, add_zero, smul_eq_mul]
  have hwT : fderiv ℝ (signShare sheets neg v o) p w = -lam * (U * b) * dT := by
    rw [map_add, map_smul, map_smul, he.2.1, hfz.2.1, smul_zero, add_zero, smul_eq_mul]
  have hwE : fderiv ℝ (faceShare sheets v o) p w = -lam * (U * b) * dE := by
    rw [map_add, map_smul, map_smul, he.2.2, hfz.2.2, smul_zero, add_zero, smul_eq_mul]
  have hwΨ : fderiv ℝ (sectorFun S'' v o) p w = lam * (Ψ * a) * b := by
    rw [map_add, map_smul, map_smul, hez.1, hf.1, smul_zero, zero_add, smul_eq_mul]
  have hwA : fderiv ℝ (faceShare S'' v o) p w = lam * (Ψ * a) * dA := by
    rw [map_add, map_smul, map_smul, hez.2.2, hf.2, smul_zero, zero_add, smul_eq_mul]
  have hdiff : ∀ {F : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ F → HasFDerivAt F (fderiv ℝ F p) p :=
    fun hF => (hF.differentiable (by simp) p).hasFDerivAt
  have dU := hdiff (contDiff_sectorFun (sheets := sheets) (v := v) (o := o))
  have dΨ := hdiff (contDiff_sectorFun (sheets := S'') (v := v) (o := o))
  have dE₀ := hdiff (contDiff_faceShare (sheets := sheets) (v := v) (o := o))
  have dT₀ := hdiff (contDiff_signShare (sheets := sheets) (neg := neg) (v := v) (o := o))
  have dA₀ := hdiff (contDiff_faceShare (sheets := S'') (v := v) (o := o))
  have hwU' : fderiv ℝ (sectorFun sheets' v o) p w =
      U * (lam * (Ψ * a) * b) + Ψ * (-lam * (U * b) * a) := by
    have h : HasFDerivAt (fun x => sectorFun sheets v o x * sectorFun S'' v o x) _ p := dU.mul dΨ
    rw [show sectorFun sheets' v o = fun x => sectorFun sheets v o x * sectorFun S'' v o x from
      funext hU', h.fderiv]
    simp [hwU, hwΨ, U, Ψ]
  have hwE' : fderiv ℝ (faceShare sheets' v o) p w =
      Ψ * (-lam * (U * b) * dE) + E * (lam * (Ψ * a) * b) +
        (U * (lam * (Ψ * a) * dA) + A₀ * (-lam * (U * b) * a)) := by
    have h : HasFDerivAt (fun x => sectorFun S'' v o x * faceShare sheets v o x +
      sectorFun sheets v o x * faceShare S'' v o x) _ p := (dΨ.mul dE₀).add (dU.mul dA₀)
    rw [show faceShare sheets' v o = fun x => sectorFun S'' v o x * faceShare sheets v o x +
      sectorFun sheets v o x * faceShare S'' v o x from funext hE', h.fderiv]
    simp [hwU, hwΨ, hwE, hwA, U, Ψ, E, A₀]
  have hwT' : fderiv ℝ (signShare sheets' neg' v o) p w =
      Ψ * (-lam * (U * b) * dT) + T * (lam * (Ψ * a) * b) +
        σ * (U * (lam * (Ψ * a) * dA) + A₀ * (-lam * (U * b) * a)) := by
    have h : HasFDerivAt (fun x => sectorFun S'' v o x * signShare sheets neg v o x +
      σ * (sectorFun sheets v o x * faceShare S'' v o x)) _ p :=
      (dΨ.mul dT₀).add ((dU.mul dA₀).const_mul σ)
    rw [show signShare sheets' neg' v o = fun x => sectorFun S'' v o x *
      signShare sheets neg v o x + σ * (sectorFun sheets v o x * faceShare S'' v o x) from
      funext hT', h.fderiv]
    simp [hwU, hwΨ, hwT, hwA, U, Ψ, T, A₀]
    ring
  refine ⟨w, fun r hr => ?_, by rw [hwU']; ring, ?_, ?_, ?_⟩
  · rw [show pointCoord r w = -lam * (U * b) * pointCoord r e + lam * (Ψ * a) * pointCoord r f by
      cases r <;> rfl]
    simp only [e, f, pointCoord_ofCoord]
    split_ifs <;> simp [he₀ r hr, hf₀ r hr]
  · rw [hwU]
    have : 0 < lam * lam * (U * b) * a := by
      have := mul_self_pos.2 (right_ne_zero_of_mul hσlam.ne)
      positivity
    linarith
  · rw [hwU, hwT, abs_mul, abs_mul (-lam * (U * b)), abs_of_pos he₀U]
    calc |-lam * (U * b)| * |dT| ≤ |-lam * (U * b)| * (2 * a) :=
          mul_le_mul_of_nonneg_left hdT (abs_nonneg _)
      _ = _ := by ring
  · -- the balance
    have hTE := abs_le.1 (abs_signShare_le_faceShare (sheets := sheets) (neg := neg) (v := v)
      (o := o) (p := p))
    have hA₀ : 0 ≤ A₀ := sum_nonneg fun f _ =>
      mul_nonneg (octantWeight_nonneg _ _ _) (sideWeight_nonneg _ _)
    have hprod : 0 ≤ (σ * E - T) * (-lam) *
        (U * b * (A₀ * Ψ) * (E * a - U * dE) + Ψ * a * (U * E) * (A₀ * b - Ψ * dA)) := by
      refine mul_nonneg ?_ (add_nonneg ?_ ?_)
      · rcases hσ with rfl | rfl
        · exact mul_nonneg (by linarith) (by linarith)
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by positivity) (by linarith)
      · exact mul_nonneg (by positivity) (by linarith)
    refine nonneg_of_mul_nonneg_right ?_ hE₀
    rw [hE' p, hT' p, hwE', hwT']
    refine hprod.trans_eq ?_
    linear_combination ((Ψ * E + U * A₀) * Ψ * lam * U * b) * he₀T

end FloerLinks.Lattice
