/-
The closed component in the long boxes of a handle slide.
-/
import Canon.Lemmas.Kirby.DiskValue.DoubledValue
import Canon.Lemmas.Kirby.DiskValue.SlideBoxes

/-!
# A closed component in the long boxes along it

A closed component runs through long boxes, which lie along it between its crossings with windows.
In each box it is one vertical ribbon.

## Main results

* `Kirby.DiskValue.IsBoxed.meetsIn_lineFigure`: the diagram with coupons in the windows and a
  closed component of the colour of two strands, in a long box.
-/

open CategoryTheory Set
open RibbonGraphB hiding strands
open FurtherNotions FurtherNotions.CubeReplace FurtherNotions.KirbyCable FurtherNotions.KirbyPlug
open FurtherNotions.KirbyValue
open scoped ContDiff

noncomputable section

namespace Kirby.DiskValue

variable {ι : Type*} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {n : ℕ} {i : Fin (n + 1) → ι} {dir : Fin (n + 1) → Bool}
  {y μ : Fin (n + 1) → ℝ} {β : ι → ℝ} {ψ : Fin (n + 1) → ℝ → ℝ} {L : Set (ℝ × ℝ × ℝ)} {ε : ℝ}
  {θ : Fin (n + 1) → ℝ → ℝ}

/-- The closed curve runs over the place `3 / 4` of a long box. -/
theorem IsBoxed.eq_of_eq (hb : IsBoxed G Ω A i dir y μ β ψ L ε θ) (hμ : ∀ j, 0 < μ j)
    (hβ : ∀ l, ε * β l ∈ Ioc (0 : ℝ) 1)
    (hrange : ∀ j, endRange (dir j) (y j) (2 * ε * μ j) ⊆ Ioo 0 1)
    (hdisj : ∀ j j', i j = i j' → j ≠ j' → Disjoint (endRange (dir j) (y j) (2 * ε * μ j))
      (endRange (dir j') (y j') (2 * ε * μ j'))) (hΩ : ∀ l, InjOn (Ω l) (Icc 0 1))
    {k : Fin (n + 1)} {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc 0 1) {s : ℝ}
    (h : G (A (tubeCoord (θ k) ε q)) = G (A (s, 0, 0))) : q.1 = 1 / 2 ∧ q.2.1 = 3 / 4 := by
  obtain ⟨k', z, hz, h1⟩ | ⟨j, v, hv, h1⟩ := hb.exists_time s
  · have h2 : tubeCoord (θ k') ε (1 / 2, 3 / 4, z) = (θ k' z, 0, 0) := by simp [tubeCoord]
    have h3 : ((1 / 2, 3 / 4, z) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      ⟨⟨by norm_num, by norm_num, hz.1⟩, by norm_num, by norm_num, hz.2⟩
    rw [h1, ← h2] at h
    obtain rfl : k = k' := by
      by_contra hk
      exact disjoint_left.1 (hb.isCubes.disjoint hk) ⟨q, hq, rfl⟩ ⟨_, h3, h.symm⟩
    rw [hb.isCubes.injOn k hq h3 h]
    exact ⟨rfl, rfl⟩
  · have h2 := hb.crossing j v hv 0 0 (by simpa using hb.pos.le) (by simpa using hb.pos.le)
    simp only [mul_zero, add_zero, sub_zero] at h2
    have hr : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
        y j + outward (dir j) * (2 * ε * μ j * (u - 3 / 4)) ∈
          endRange (dir j) (y j) (2 * ε * μ j) := fun j u hu => by
      have h3 := mul_pos hb.pos (hμ j)
      cases dir j <;> simp only [endRange, outward, if_true, if_false, Bool.false_eq_true] <;>
        constructor <;> nlinarith [hu.1, hu.2]
    have h3 : y j ∈ endRange (dir j) (y j) (2 * ε * μ j) := by
      simpa using hr j (3 / 4) (by norm_num)
    have h4 : ((1 / 2, y j, 1 / 2 - outward (dir j) * v) : ℝ × ℝ × ℝ) ∈
        Icc (0 : ℝ × ℝ × ℝ) 1 := by
      have h4 := hrange j h3
      refine ⟨⟨by norm_num, h4.1.le, ?_⟩, by norm_num, h4.2.le, ?_⟩ <;> cases dir j <;>
        simp only [outward, if_true, if_false, Bool.false_eq_true, Prod.snd_zero, Prod.snd_one] <;>
        linarith [hv.1, hv.2]
    rw [h1, h2] at h
    obtain ⟨e, he, hi⟩ := hb.exists_end k (i j) q hq ⟨_, h4, h.symm⟩
    obtain ⟨p, hp, h5, h6, h7, -⟩ := hb.exists_eq_end hμ hβ hrange (k, e) he
    rw [← hi] at h
    obtain rfl := hΩ _ h4 hp (h.symm.trans h5)
    obtain rfl : j = crossingAt (k, e) := by
      by_contra hj
      exact (hdisj _ _ hi.symm hj).ne_of_mem h3 (hr _ _ (coord_mem_Icc hq).2.1) h7
    have h8 := mul_pos hb.pos (hμ (crossingAt (k, e)))
    have h9 := (mul_eq_zero_iff_left (hβ (i (crossingAt (k, e)))).1.ne').1 (add_eq_left.1 h6.symm)
    have h10 := (mul_eq_zero_iff_left (by linarith)).1
      ((mul_eq_zero_iff_left (outward_ne_zero _)).1 (add_eq_left.1 h7.symm))
    exact ⟨by linarith, by linarith⟩

/-- The derivative of the coordinates in a tube of a box. -/
theorem fderiv_tubeCoord {θ : ℝ → ℝ} {q : ℝ × ℝ × ℝ} (hθ : DifferentiableAt ℝ θ q.2.2)
    (v : ℝ × ℝ × ℝ) : fderiv ℝ (tubeCoord θ ε) q v =
      (v.2.2 * deriv θ q.2.2, -(2 * ε * v.2.1), ε * v.1) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) q
  have h' : HasFDerivAt (tubeCoord θ ε) _ q :=
    (hθ.hasDerivAt.comp_hasFDerivAt q h.snd.snd).prodMk
      (((h.snd.fst.const_sub (3 / 4)).const_mul (2 * ε)).prodMk
        ((h.fst.sub_const (1 / 2)).const_mul ε))
  rw [h'.fderiv]
  simp [mul_comm]

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ}

/-- **The closed component in a long box** is one vertical ribbon of the colour of two strands. -/
theorem IsBoxed.meetsIn_lineFigure (hb : IsBoxed G Ω A i dir y μ β ψ L ε θ)
    (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hGi : Function.Injective G)
    {P Q : Boundary (KirbyFeet N)} {D : Diagram P Q}
    (hp : Prod.fst '' D.figure.1 = G '' (L ∪ range fun s => A (s, 0, 0)))
    (hframe : ∀ s, ∃ c : ℝ, (G (A (s, 0, 0)), fderiv ℝ (G ∘ A) (s, 0, 0) (0, 0, 1) +
      c • fderiv ℝ (G ∘ A) (s, 0, 0) (1, 0, 0)) ∈ framedPoints D.figure)
    (htan : ∀ z ∈ D.figure.1, ∀ s, z.1 = G (A (s, 0, 0)) →
      ∃ x < (0 : ℝ), z.2.1 = x • fderiv ℝ (G ∘ A) (s, 0, 0) (1, 0, 0))
    {Δ : ι → Set (ℝ × ℝ × ℝ)} {Z : ι → Boundary (KirbyFeet N)}
    (hw : ∀ l, IsWindow D.figure (Δ l) (Ω l) (Z l)) (hμ : ∀ j, 0 < μ j)
    (hβ : ∀ l, 0 < β l ∧ ε * β l ≤ 1)
    (hrange : ∀ j, endRange (dir j) (y j) (2 * ε * μ j) ⊆ Ioo 0 1)
    (hdisj : ∀ j j', i j = i j' → j ≠ j' → Disjoint (endRange (dir j) (y j) (2 * ε * μ j))
      (endRange (dir j') (y j') (2 * ε * μ j'))) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    {g : ι → Arrow (KirbyFeet N)} (k : Fin (n + 1)) :
    MeetsIn (couponed (doubled (range fun s => G (A (s, 0, 0))) D.figure) Ω δ g)
      (G ∘ A ∘ tubeCoord (θ k) ε) (lineFigure (3 / 4) (strands 2) true (Icc 0 1)) := by
  have hΩ : ∀ l, InjOn (Ω l) (Icc 0 1) := fun l => (hw l).injOn
  have hβ := fun l => (⟨mul_pos hb.pos (hβ l).1, (hβ l).2⟩ : ε * β l ∈ Ioc (0 : ℝ) 1)
  -- the coupons stand between the ends of the boxes
  have h1 : ∀ l, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      G (A (tubeCoord (θ k) ε q)) = Ω l p → p.2.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) := by
    intro l q hq p hp h
    obtain ⟨e, he, rfl⟩ := hb.exists_end k l q hq ⟨p, hp, h.symm⟩
    obtain ⟨p', hp', h2, h3⟩ := hb.exists_mem hμ hβ hrange (k, e) he
    rwa [hΩ _ hp hp' (h.symm.trans h2)]
  -- the coordinates of the box
  have hcoord : ∀ t : ℝ, tubeCoord (θ k) ε (1 / 2, 3 / 4, t) = (θ k t, 0, 0) := fun t => by
    simp [tubeCoord]
  have hd : ∀ t r w : ℝ,
      fderiv ℝ (G ∘ A ∘ tubeCoord (θ k) ε) (1 / 2, 3 / 4, t) (r, 0, w) =
        (w * deriv (θ k) t) • fderiv ℝ (G ∘ A) (θ k t, 0, 0) (1, 0, 0) +
          (ε * r) • fderiv ℝ (G ∘ A) (θ k t, 0, 0) (0, 0, 1) := by
    intro t r w
    rw [← Function.comp_assoc, fderiv_comp _ ((hG.comp hA).differentiable (by simp) _)
      ((contDiff_tubeCoord (hb.contDiff k) ε).differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, fderiv_tubeCoord ((hb.contDiff k).differentiable (by simp) _),
      hcoord, ← map_smul, ← map_smul, ← map_add]
    simp
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨⟨z, hz, rfl⟩, -⟩, q, hq, hqz⟩
    have hqz : G (A (tubeCoord (θ k) ε q)) = z.1 := hqz
    obtain ⟨p, hp', e⟩ := hp.subset (mem_image_of_mem _ hz)
    obtain rfl := hGi (hqz.trans e.symm)
    obtain ⟨s, hs⟩ := hp'.resolve_left (hb.notMem k q hq)
    obtain ⟨h2, h3⟩ := hb.eq_of_eq hμ hβ hrange hdisj hΩ hq (congrArg G hs.symm)
    obtain ⟨q₁, q₂, t⟩ := q
    obtain rfl : q₁ = 1 / 2 := h2
    obtain rfl : q₂ = 3 / 4 := h3
    have ht : t ∈ Icc (0 : ℝ) 1 := (coord_mem_Icc hq).2.2
    have hθ := hb.deriv_neg k t ht
    rw [hcoord] at hqz
    obtain ⟨x, hx, h4⟩ := htan z hz _ hqz.symm
    obtain ⟨c, z', hz', e'⟩ := hframe (θ k t)
    obtain ⟨h5, h6⟩ := Prod.mk.inj e'
    obtain ⟨x', hx', h7⟩ := htan z' hz' _ h5
    obtain ⟨-, l, r, hl, h8⟩ := D.exists_smul_of_mem_figure hz' hz (h5.trans hqz)
    refine ⟨_, mem_lineFigure_iff.2 ⟨t, ht, x / deriv (θ k) t, div_pos_of_neg_of_neg hx hθ, l / ε,
      div_pos hl hb.pos, (l * c + r * x') / deriv (θ k) t, rfl⟩,
      Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · exact (congrArg (fun q => G (A q)) (hcoord t)).trans hqz
    · refine (hd t 0 _).trans ?_
      rw [h4, outward, if_pos rfl, mul_one, div_mul_cancel₀ _ hθ.ne, mul_zero, zero_smul, add_zero]
    · refine (hd t _ _).trans ?_
      rw [h8, h6, h7, div_mul_cancel₀ _ hθ.ne, mul_div_cancel₀ _ hb.pos.ne']
      module
    · exact (if_pos ⟨_, hqz⟩).symm
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht, a, ha, b, hb', w, rfl⟩ := mem_lineFigure_iff.1 hz
    have hθ := hb.deriv_neg k t ht
    obtain ⟨c, z', hz', e'⟩ := hframe (θ k t)
    obtain ⟨h5, h6⟩ := Prod.mk.inj e'
    obtain ⟨x', hx', h7⟩ := htan z' hz' _ h5
    have h8 : ((1 / 2, 3 / 4, t) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      ⟨⟨by norm_num, by norm_num, ht.1⟩, by norm_num, by norm_num, ht.2⟩
    refine ⟨⟨⟨_, D.mem_figure_rescale hz' (div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha hθ) hx')
      (mul_pos hb.pos hb') ((w * deriv (θ k) t - ε * b * c) / x'), ?_⟩, ?_⟩, _, h8, rfl⟩
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact h5.trans (congrArg (fun q => G (A q)) (hcoord t)).symm
      · refine Eq.trans ?_ (hd t 0 _).symm
        simp only
        rw [h7, smul_smul, div_mul_cancel₀ _ hx'.ne, outward, if_pos rfl]
        module
      · refine Eq.trans ?_ (hd t _ _).symm
        simp only
        rw [h6, h7, smul_smul, div_mul_cancel₀ _ hx'.ne]
        module
      · exact if_pos ⟨_, h5.symm⟩
    · intro hz
      obtain ⟨l, p, hp, e⟩ := mem_iUnion.1 hz
      exact h1 l _ h8 p hp.1 e.symm (Ioo_subset_Icc_self hp.2)
  · refine (eq_empty_of_forall_notMem ?_).trans (image_empty _).symm
    rintro _ ⟨⟨l, rfl⟩, _, ⟨p, rfl⟩, q, hq, hqp⟩
    have h2 := h1 l q hq _ (slot_mem hδ p.2) hqp
    refine h2 ⟨?_, ?_⟩ <;> simp only [slot] <;> linarith [p.2.2.1, p.2.2.2]

end Kirby.DiskValue

end
