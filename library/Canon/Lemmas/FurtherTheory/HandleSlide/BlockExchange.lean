/-
The factors of a sum along the side change places.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Regluing
import Canon.Lemmas.FurtherTheory.HandleSlide.TensorFrame

/-!
# Exchanging the factors of a sum along the side

The sums `M ⊗ N` and `N ⊗ M` are frames in which the cobordisms `M` and `N` are put in.  A motion of
the square, at every height, which exchanges the two places gives a homeomorphism of the two sums.

## Main results

* `FurtherTheory.HandleSlide.exists_homeomorph_of_exchange`: the homeomorphism.
-/

open Set Function Topology FiniteTypeFoundations

noncomputable section

namespace FurtherTheory.HandleSlide

variable {g f h k : ℕ} {ℓ : ℝ} {Ψ : C(Icc (-1 : ℝ) 1 × ℝ × ℝ, ℝ × ℝ)}

/-- The height of a point of the cube. -/
def height (q : Space) : Icc (-1 : ℝ) 1 :=
  projIcc (-1) 1 (by norm_num) (q 2)

@[fun_prop]
theorem continuous_height : Continuous height :=
  continuous_projIcc.comp (by fun_prop)

theorem coe_height {q : Space} (h : |q 2| ≤ 1) : (height q : ℝ) = q 2 :=
  congrArg Subtype.val (projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (abs_le.1 h))

/-- A family of maps of the plane, one at each height, as a map of the space. -/
def levelwise (Ψ : C(Icc (-1 : ℝ) 1 × ℝ × ℝ, ℝ × ℝ)) : C(Space, Space) :=
  ⟨fun q => !₂[(Ψ (height q, q 0, q 1)).1, (Ψ (height q, q 0, q 1)).2, q 2], by fun_prop⟩

theorem levelwise_injective (hb : ∀ z, Bijective fun p => Ψ (z, p)) : Injective (levelwise Ψ) :=
  fun p q e => by
    have e0 : (Ψ (height p, p 0, p 1)).1 = (Ψ (height q, q 0, q 1)).1 :=
      (congrArg (fun s : Space => s 0) e :)
    have e1 : (Ψ (height p, p 0, p 1)).2 = (Ψ (height q, q 0, q 1)).2 :=
      (congrArg (fun s : Space => s 1) e :)
    have e2 : p 2 = q 2 := (congrArg (fun s : Space => s 2) e :)
    rw [height, e2] at e0 e1
    obtain ⟨h0, h1⟩ := Prod.mk_inj.1 ((hb (height q)).injective (Prod.ext e0 e1))
    exact space_ext h0 h1 e2

/-- A bijection of the plane which fixes all points outside of the open square preserves the
square. -/
theorem abs_le_one_iff_of_fix {ψ : ℝ × ℝ → ℝ × ℝ} (hb : Bijective ψ)
    (hfix : ∀ p, 1 ≤ max |p.1| |p.2| → ψ p = p) (p : ℝ × ℝ) :
    max |(ψ p).1| |(ψ p).2| ≤ 1 ↔ max |p.1| |p.2| ≤ 1 := by
  constructor <;> intro h <;> by_contra hlt
  · exact hlt (hfix p (not_le.1 hlt).le ▸ h)
  · exact hlt ((hb.injective (hfix _ (not_le.1 hlt).le)).symm ▸ h)

theorem cubeNorm_levelwise_le_iff (hb : ∀ z, Bijective fun p => Ψ (z, p))
    (hfix : ∀ z p, 1 ≤ max |p.1| |p.2| → Ψ (z, p) = p) {q : Space} :
    cubeNorm (levelwise Ψ q) ≤ 1 ↔ cubeNorm q ≤ 1 := by
  have := abs_le_one_iff_of_fix (hb (height q)) (hfix (height q)) (q 0, q 1)
  exact max_le_iff.trans ((and_congr_left' this).trans max_le_iff.symm)

theorem levelwise_surjective (hb : ∀ z, Bijective fun p => Ψ (z, p)) : Surjective (levelwise Ψ) :=
  fun w => by
    obtain ⟨p, hp⟩ := (hb (height w)).surjective (w 0, w 1)
    refine ⟨!₂[p.1, p.2, w 2], space_ext ?_ ?_ rfl⟩
    exacts [(congrArg Prod.fst hp :), (congrArg Prod.snd hp :)]

/-- The left and the right face do not reach the core. -/
theorem IsFrame.side_notMem {M : Cobordism g f} {ω : C(frame ℓ, M.carrier)} {C : Set M.carrier}
    (hω : IsFrame M ω C) (h1 : ℓ < 1) {p : sideFaces} (hp : |(p : Space) 0| = 1) : M.side p ∉ C :=
  fun h => (hp.symm.trans_le ((hω.param_mem_iff (modelSide g f p)).1 h).1).not_gt h1

/-- Only outer points of a cube share their place with points of the frames. -/
theorem isOuter_of_place (h1 : ℓ ≤ 1) {a : frame ℓ ⊕ frame ℓ} {q : Space} (hq : cubeNorm q ≤ 1)
    (e : place g f h k a = leftPlace g f h k q ∨ place g f h k a = rightPlace g f h k q) :
    IsOuter ℓ q := by
  rcases a with a | a <;> rcases e with e | e
  · exact leftPlace_injOn a.2.1 hq e ▸ a.2.2
  · exact Or.inl (h1.trans_eq (by rw [((leftPlace_eq_rightPlace_iff a.2.1 hq).1 e).2.1]; simp))
  · exact Or.inl (h1.trans_eq (by rw [((leftPlace_eq_rightPlace_iff hq a.2.1).1 e.symm).1]; simp))
  · exact rightPlace_injOn a.2.1 hq e ▸ a.2.2

theorem cubeNorm_place_le (a : frame ℓ ⊕ frame ℓ) : cubeNorm (place g f h k a) ≤ 1 := by
  rcases a with a | a <;> obtain ⟨a0, a1, a2⟩ := cubeNorm_le_one_iff.1 a.2.1
  · exact cubeNorm_le_one_iff.2 ⟨abs_sideLeftCoord_le a0 a2, a1, a2⟩
  · exact cubeNorm_le_one_iff.2 ⟨abs_sideRightCoord_le a0 a2, a1, a2⟩

/-- **The factors of a sum change places.**  A family `Ψ` of bijections of the plane, one at each
height, fixes all points outside of the open square and exchanges the middle parts of the squares of
the two factors.  It induces a homeomorphism of `M ⊗ N` with `N ⊗ M`. -/
theorem exists_homeomorph_of_exchange {M : Cobordism g f} {N : Cobordism h k}
    {P : Cobordism (g + h) (f + k)} {Q : Cobordism (h + g) (k + f)}
    (hP : Cobordism.IsTensor M N P) (hQ : Cobordism.IsTensor N M Q) (h0 : 0 < ℓ) (h1 : ℓ < 1)
    (hg : IsWide g ℓ) (hf : IsWide f ℓ) (hh : IsWide h ℓ) (hk : IsWide k ℓ)
    (hb : ∀ z, Bijective fun p => Ψ (z, p)) (hfix : ∀ z p, 1 ≤ max |p.1| |p.2| → Ψ (z, p) = p)
    (hl : ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y, |y| ≤ 1 / 2 →
      Ψ (z, sideLeftCoord g f h k x z, y) = (sideRightCoord h k g f x z, y))
    (hr : ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y, |y| ≤ 1 / 2 →
      Ψ (z, sideRightCoord g f h k x z, y) = (sideLeftCoord h k g f x z, y)) :
    ∃ F : P.carrier ≃ₜ Q.carrier, (∀ p, F (P.side p) = Q.side p) ∧
      (∀ (x : standardSurface (g + h)) (y : standardSurface (h + g)),
        levelwise Ψ !₂[(x : Space) 0, (x : Space) 1, 1] = !₂[(y : Space) 0, (y : Space) 1, 1] →
        (y : Space) 2 = (x : Space) 2 → F (P.top x) = Q.top y) ∧
      ∀ (x : standardSurface (f + k)) (y : standardSurface (k + f)),
        levelwise Ψ !₂[(x : Space) 0, (x : Space) 1, -1] = !₂[(y : Space) 0, (y : Space) 1, -1] →
        (y : Space) 2 = (x : Space) 2 → F (P.bottom x) = Q.bottom y := by
  obtain ⟨i, j, hi, hj, hc, hm, tl, tr, bl, br, sl, sr⟩ := hP
  obtain ⟨i', j', hi', hj', hc', hm', tl', tr', bl', br', sl', sr'⟩ := hQ
  obtain ⟨ω, C, hω⟩ := exists_isFrame M h0 hg hf
  obtain ⟨ω', C', hω'⟩ := exists_isFrame N h0 hh hk
  have := M.compactSpace
  have := N.compactSpace
  have := P.isTopologicalManifold.t2Space
  have := Q.isTopologicalManifold.t2Space
  have : CompactSpace C := isCompact_iff_compactSpace.1 hω.isClosed.isCompact
  have : CompactSpace C' := isCompact_iff_compactSpace.1 hω'.isClosed.isCompact
  -- the cores stay apart
  have hsep : ∀ m n, i m = j n → m ∉ C ∧ n ∉ C' := fun m n e => by
    obtain ⟨y, z, rfl, rfl⟩ := (hm m n).1 e
    exact ⟨hω.side_notMem h1 (by simp [rightFace]), hω'.side_notMem h1 (by simp [leftFace])⟩
  have hsep' : ∀ n m, i' n = j' m → n ∉ C' ∧ m ∉ C := fun n m e => by
    obtain ⟨y, z, rfl, rfl⟩ := (hm' n m).1 e
    exact ⟨hω'.side_notMem h1 (by simp [rightFace]), hω.side_notMem h1 (by simp [leftFace])⟩
  -- the blocks change places
  have hout : ∀ {p : Space}, ¬ IsOuter ℓ p → |p 0| ≤ ℓ ∧ |p 1| ≤ 1 / 2 := fun hp =>
    ⟨(not_le.1 fun h => hp (Or.inl h)).le, (not_le.1 fun h => hp (Or.inr h)).le⟩
  have hEl : ∀ {q : Space}, cubeNorm q ≤ 1 → |q 0| ≤ ℓ ∧ |q 1| ≤ 1 / 2 →
      levelwise Ψ (leftPlace g f h k q) = rightPlace h k g f q := fun {q} hq hq' => by
    have e := hl (height q) (q 0) (abs_le.1 hq'.1) (q 1) hq'.2
    rw [coe_height (cubeNorm_le_one_iff.1 hq).2.2] at e
    exact space_ext (congrArg Prod.fst e :) (congrArg Prod.snd e :) rfl
  have hEr : ∀ {q : Space}, cubeNorm q ≤ 1 → |q 0| ≤ ℓ ∧ |q 1| ≤ 1 / 2 →
      levelwise Ψ (rightPlace g f h k q) = leftPlace h k g f q := fun {q} hq hq' => by
    have e := hr (height q) (q 0) (abs_le.1 hq'.1) (q 1) hq'.2
    rw [coe_height (cubeNorm_le_one_iff.1 hq).2.2] at e
    exact space_ext (congrArg Prod.fst e :) (congrArg Prod.snd e :) rfl
  have hE := levelwise_injective hb
  let s : C(frame ℓ ⊕ frame ℓ, P.carrier) := ⟨Sum.elim (i ∘ ω) (j ∘ ω'), by fun_prop⟩
  let t : C(frame ℓ ⊕ frame ℓ, Q.carrier) := ⟨Sum.elim (j' ∘ ω) (i' ∘ ω'), by fun_prop⟩
  let c : C(C ⊕ C', P.carrier) := ⟨Sum.elim (fun m => i m) (fun n => j n), by fun_prop⟩
  let d : C(C ⊕ C', Q.carrier) := ⟨Sum.elim (fun m => j' m) (fun n => i' n), by fun_prop⟩
  let π : C(frame ℓ ⊕ frame ℓ, Space) := ⟨place g f h k, by unfold place; fun_prop⟩
  let ρ : C(frame ℓ ⊕ frame ℓ, Space) :=
    ⟨fun a => place h k g f a.swap, by unfold place; fun_prop⟩
  have hswap : ∀ a, t a = Sum.elim (i' ∘ ω') (j' ∘ ω) a.swap := by rintro (a | a) <;> rfl
  have hAP : ∀ a, ∃ b, levelwise Ψ (π a) = ρ b := fun a => by
    rcases exists_place (g := h) (f := k) (h := g) (k := f)
      ((cubeNorm_levelwise_le_iff hb hfix).2 (cubeNorm_place_le a)) with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
    · exact ⟨Sum.inr ⟨q, hq, by_contra fun ho => ho (isOuter_of_place h1.le hq
        (Or.inr (hE ((hEr hq (hout ho)).trans e)).symm))⟩, e.symm⟩
    · exact ⟨Sum.inl ⟨q, hq, by_contra fun ho => ho (isOuter_of_place h1.le hq
        (Or.inl (hE ((hEl hq (hout ho)).trans e)).symm))⟩, e.symm⟩
  obtain ⟨F, hFc, hFs⟩ := exists_homeomorph_of_reglued s t c d π ρ (levelwise Ψ) hE
    (by
      rintro (m | m) (n | n) e
      · exact congrArg Sum.inl (Subtype.ext (hi.injective e))
      · exact absurd m.2 (hsep _ _ e).1
      · exact absurd n.2 (hsep _ _ e.symm).1
      · exact congrArg Sum.inr (Subtype.ext (hj.injective e)))
    (by
      rintro (m | m) (n | n) e
      · exact congrArg Sum.inl (Subtype.ext (hj'.injective e))
      · exact absurd m.2 (hsep' _ _ e.symm).2
      · exact absurd n.2 (hsep' _ _ e).2
      · exact congrArg Sum.inr (Subtype.ext (hi'.injective e)))
    (frames_eq_iff h1.le hi.injective hj.injective hm hω hω')
    (fun a b => by
      rw [hswap, hswap]
      exact frames_eq_iff h1.le hi'.injective hj'.injective hm' hω' hω a.swap b.swap)
    (fun p => by
      rcases hc.symm.subset (mem_univ p) with ⟨m, rfl⟩ | ⟨n, rfl⟩
      · exact (hω.mem_or m).elim (fun hm => Or.inr ⟨Sum.inl ⟨m, hm⟩, rfl⟩)
          fun ⟨q, hq⟩ => Or.inl ⟨Sum.inl q, congrArg i hq⟩
      · exact (hω'.mem_or n).elim (fun hn => Or.inr ⟨Sum.inr ⟨n, hn⟩, rfl⟩)
          fun ⟨q, hq⟩ => Or.inl ⟨Sum.inr q, congrArg j hq⟩)
    (fun q => by
      rcases hc'.symm.subset (mem_univ q) with ⟨n, rfl⟩ | ⟨m, rfl⟩
      · exact (hω'.mem_or n).elim (fun hn => Or.inr ⟨Sum.inr ⟨n, hn⟩, rfl⟩)
          fun ⟨q, hq⟩ => Or.inl ⟨Sum.inr q, congrArg i' hq⟩
      · exact (hω.mem_or m).elim (fun hm => Or.inr ⟨Sum.inl ⟨m, hm⟩, rfl⟩)
          fun ⟨q, hq⟩ => Or.inl ⟨Sum.inl q, congrArg j' hq⟩)
    hAP
    (fun b => by
      obtain ⟨v, hv⟩ := levelwise_surjective hb (ρ b)
      rcases exists_place (g := g) (f := f) (h := h) (k := k) ((cubeNorm_levelwise_le_iff hb hfix).1
        ((congrArg cubeNorm hv).trans_le (cubeNorm_place_le b.swap))) with
        ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ⟨Sum.inl ⟨q, hq, by_contra fun ho => ho (isOuter_of_place h1.le hq
          (Or.inr (hv.symm.trans (hEl hq (hout ho)))))⟩, hv⟩
      · exact ⟨Sum.inr ⟨q, hq, by_contra fun ho => ho (isOuter_of_place h1.le hq
          (Or.inl (hv.symm.trans (hEr hq (hout ho)))))⟩, hv⟩)
    (by
      rintro (a | a) (m | n) e
      · have hm := hi.injective e
        exact ⟨hEl a.2.1 (hω.le_of_mem a (hm ▸ m.2)), congrArg j' hm⟩
      · exact absurd n.2 (hsep _ _ e).2
      · exact absurd m.2 (hsep _ _ e.symm).1
      · have hn := hj.injective e
        exact ⟨hEr a.2.1 (hω'.le_of_mem a (hn ▸ n.2)), congrArg i' hn⟩)
    (by
      rintro (a | a) (m | n) e
      · have hm := hj'.injective e
        exact ⟨hEl a.2.1 (hω.le_of_mem a (hm ▸ m.2)), congrArg i hm⟩
      · exact absurd n.2 (hsep' _ _ e.symm).1
      · exact absurd m.2 (hsep' _ _ e).2
      · have hn := hi'.injective e
        exact ⟨hEr a.2.1 (hω'.le_of_mem a (hn ▸ n.2)), congrArg j hn⟩)
  have hF : ∀ a b, levelwise Ψ (place g f h k a) = place h k g f b →
      F (Sum.elim (i ∘ ω) (j ∘ ω') a) = Sum.elim (i' ∘ ω') (j' ∘ ω) b := fun a b e => by
    have := hFs a b.swap (e.trans (congrArg (place h k g f) b.swap_swap.symm))
    rwa [hswap, Sum.swap_swap] at this
  refine ⟨F, fun p => ?_, fun x y hxy h2 => ?_, fun x y hxy h2 => ?_⟩
  · obtain ⟨a, ha, hpa⟩ := exists_side_eq h1.le hω hω' sl sr p
    obtain ⟨b, hb, hpb⟩ := exists_side_eq h1.le hω' hω sl' sr' p
    rw [hpa, hpb]
    refine hF a b ?_
    rw [ha, hb]
    have e := hfix (height p) ((p : Space) 0, (p : Space) 1) p.2.1.ge
    exact space_ext (congrArg Prod.fst e :) (congrArg Prod.snd e :) rfl
  · rcases exists_place_top (k := k) (f := f) hg hh x with ⟨hx, a, ha⟩ | ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩
    · obtain ⟨b, hb⟩ := hAP a
      have e : (x : Space) + vertical = !₂[(x : Space) 0, (x : Space) 1, 1] :=
        space_ext (by simp [vertical]) (by simp [vertical]) (by simp [vertical, hx])
      have e' : (y : Space) + vertical = !₂[(y : Space) 0, (y : Space) 1, 1] :=
        space_ext (by simp [vertical]) (by simp [vertical]) (by simp [vertical, h2, hx])
      have hy : levelwise Ψ (place g f h k a) = y + vertical := by rw [ha, e, hxy, e']
      rw [top_eq_frames hω hω' hg hh tl tr hx ha,
        top_eq_frames hω' hω hh hg tl' tr' (h2.trans hx) (hb.symm.trans hy)]
      exact hF a _ hb
    · have e := hEl (q := !₂[(x : Space) 0, (x : Space) 1, 1])
        (cubeNorm_le_one_iff.2 ⟨x.2.1, x.2.2.1, by simp⟩) hx
      rw [leftPlace_top, rightPlace_top] at e
      have e' := hxy.symm.trans e
      have hy : y = sumRight h g x := Subtype.ext
        (space_ext (congrArg (fun s : Space => s 0) e' :) (congrArg (fun s : Space => s 1) e' :) h2)
      rw [hy, tl, tr']
      exact hFc (Sum.inl ⟨M.top x, (hω.param_mem_iff (modelTop g f x)).2 (by
        simpa [modelTop, vertical] using hx)⟩)
    · have e := hEr (q := !₂[(x : Space) 0, (x : Space) 1, 1])
        (cubeNorm_le_one_iff.2 ⟨x.2.1, x.2.2.1, by simp⟩) hx
      rw [rightPlace_top, leftPlace_top] at e
      have e' := hxy.symm.trans e
      have hy : y = sumLeft h g x := Subtype.ext
        (space_ext (congrArg (fun s : Space => s 0) e' :) (congrArg (fun s : Space => s 1) e' :) h2)
      rw [hy, tr, tl']
      exact hFc (Sum.inr ⟨N.top x, (hω'.param_mem_iff (modelTop h k x)).2 (by
        simpa [modelTop, vertical] using hx)⟩)
  · rcases exists_place_bottom (g := g) (h := h) hf hk x with
      ⟨hx, a, ha⟩ | ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩
    · obtain ⟨b, hb⟩ := hAP a
      have e : (x : Space) - vertical = !₂[(x : Space) 0, (x : Space) 1, -1] :=
        space_ext (by simp [vertical]) (by simp [vertical]) (by simp [vertical, hx])
      have e' : (y : Space) - vertical = !₂[(y : Space) 0, (y : Space) 1, -1] :=
        space_ext (by simp [vertical]) (by simp [vertical]) (by simp [vertical, h2, hx])
      have hy : levelwise Ψ (place g f h k a) = y - vertical := by rw [ha, e, hxy, e']
      rw [bottom_eq_frames hω hω' hf hk bl br hx ha,
        bottom_eq_frames hω' hω hk hf bl' br' (h2.trans hx) (hb.symm.trans hy)]
      exact hF a _ hb
    · have e := hEl (q := !₂[(x : Space) 0, (x : Space) 1, -1])
        (cubeNorm_le_one_iff.2 ⟨x.2.1, x.2.2.1, by simp⟩) hx
      rw [leftPlace_bottom, rightPlace_bottom] at e
      have e' := hxy.symm.trans e
      have hy : y = sumRight k f x := Subtype.ext
        (space_ext (congrArg (fun s : Space => s 0) e' :) (congrArg (fun s : Space => s 1) e' :) h2)
      rw [hy, bl, br']
      exact hFc (Sum.inl ⟨M.bottom x, (hω.param_mem_iff (modelBottom g f x)).2 (by
        simpa [modelBottom, vertical] using hx)⟩)
    · have e := hEr (q := !₂[(x : Space) 0, (x : Space) 1, -1])
        (cubeNorm_le_one_iff.2 ⟨x.2.1, x.2.2.1, by simp⟩) hx
      rw [rightPlace_bottom, leftPlace_bottom] at e
      have e' := hxy.symm.trans e
      have hy : y = sumLeft k f x := Subtype.ext
        (space_ext (congrArg (fun s : Space => s 0) e' :) (congrArg (fun s : Space => s 1) e' :) h2)
      rw [hy, br, bl']
      exact hFc (Sum.inr ⟨N.bottom x, (hω'.param_mem_iff (modelBottom h k x)).2 (by
        simpa [modelBottom, vertical] using hx)⟩)

end FurtherTheory.HandleSlide

end
