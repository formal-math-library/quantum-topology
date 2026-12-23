/-
The circle bundle over the Möbius band is a node with two solid tori.
-/
import Canon.Lemmas.FurtherTheory.CrosscapFilling
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsSymmetry
import Canon.Lemmas.FurtherProofs.GraphManifold.Uniqueness

/-!
# Solid tori and the bundle over the Möbius band

A solid torus that is attached to a boundary torus of the pair of pants times the circle is attached
by a gluing: only its meridian matters.  The circle bundle over the Möbius band, with orientable
total space, fibres over the disc with two exceptional fibres of order two, so it is made of the
pair of pants times the circle and two solid tori.

## Main results

* `GraphManifold.exists_isAttached_solid`
* `GraphManifold.exists_realises_moebius`
-/

open Topology Manifold3 Set Metric

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- **A solid torus with given meridian is attached by a gluing.** -/
theorem exists_isAttached_solid {M : Type u} [TopologicalSpace M]
    {j : holedAnnulus 1 × Circle → M} (hj : IsClosedEmbedding j) {i : Fin 3} (A : Gluing)
    {g : closedBall (0 : ℂ) 1 × Circle → M} (hg : IsClosedEmbedding g)
    (hint : range j ∩ range g = range (j ∘ pantsTorus i))
    (hbd : g '' {x | ‖(x.1 : ℂ)‖ = 1} = range (j ∘ pantsTorus i))
    (hm : ∀ u, g (solidTorusMeridian u) = j (pantsTorus i (A.homeo (u, 1)))) :
    ∃ f : Circle × Circle → range g,
      IsAttached j i A (range g) f ∧ Code.solid.Realises (range g) f := by
  have h1 : IsEmbedding (j ∘ pantsTorus i ∘ A.homeo) :=
    (hj.comp ((isClosedEmbedding_pantsTorus i).comp A.homeo.isClosedEmbedding)).isEmbedding
  have h2 : range (j ∘ pantsTorus i ∘ A.homeo) = g '' range torusToSolidTorus := by
    rw [range_torusToSolidTorus, hbd, ← Function.comp_assoc, A.homeo.surjective.range_comp]
  obtain ⟨a, ha⟩ := exists_homeomorph_of_range_eq_image h1 hg.isEmbedding h2
  let b := isEmbedding_torusToSolidTorus.toHomeomorph
  have hb : ∀ p, (b ((a.trans b.symm) p) : closedBall (0 : ℂ) 1 × Circle) = a p := fun p => by
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  obtain ⟨Ψ, hΨ, -⟩ := SolidTorusExtension.exists_homeomorph_extension (a.trans b.symm) fun u => by
    refine b.injective (Subtype.ext ((hb _).trans (hg.injective ((ha _).trans ?_))))
    exact (hm u).symm
  let e : closedBall (0 : ℂ) 1 × Circle ≃ₜ range g := Ψ.trans hg.isEmbedding.toHomeomorph
  have he : ∀ p, (e (torusToSolidTorus p) : M) = j (pantsTorus i (A.homeo p)) := fun p => by
    refine Eq.trans ?_ (ha p)
    rw [← hb]
    exact congrArg g (hΨ p.1 p.2)
  exact ⟨e ∘ torusToSolidTorus, ⟨hg.isClosed_range, hint, he⟩, e, fun z w => rfl⟩

/-- A rational number is the slope of the meridian of a gluing. -/
theorem exists_gluing_of_slope (r : ℚ) :
    ∃ A : Gluing, A.1 0 0 = r.den ∧ ∀ (i : Fin 3) (u : Circle),
      slopeCurve (boundaryCircle 1 i) r u = pantsTorus i (A.homeo (u, 1)) := by
  obtain ⟨a, b, h⟩ : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 r.reduced
  refine ⟨⟨!![r.den, a; r.num, -b], ?_⟩, rfl, fun i u => ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination -h
  · simp [Gluing.homeo_apply, Torus.monomialMap_apply, pantsTorus, slopeCurve]

open FurtherTheory FurtherTheory.TwistedProduct FurtherTheory.CrosscapFilling in
/-- **The circle bundle over the Möbius band**, with orientable total space, is made of the pair of
pants times the circle and two solid tori around which the fibre winds twice. -/
theorem exists_realises_moebius {N : Type u} [TopologicalSpace N] [T2Space N]
    {P : (Circle × ℝ) × Circle → N} (hP : Continuous P)
    (hflip : ∀ σ t v, P ((-σ, -t), v⁻¹) = P ((σ, t), v))
    (hker : ∀ x y : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 → |y.1.2| ≤ 1 → P x = P y →
      y = x ∨ y = ((-x.1.1, -x.1.2), x.2⁻¹))
    (hs : ∀ n, ∃ x : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 ∧ P x = n) :
    ∃ (A B : Gluing) (φ : Circle × Circle → N), A.1 0 0 = 2 ∧ B.1 0 0 = 2 ∧
      (Code.node A .solid B .solid).Realises N φ ∧
        range φ = range fun x : Circle × Circle => P ((x.1, 1), x.2) := by
  let Q : (Circle × Circle) × unitInterval → N := fun x => P ((x.1.2, 2 * x.2 - 1), x.1.1)
  have hQ : Continuous Q := by fun_prop
  have hQf : ∀ x, Q (TwistedProduct.flip x) = Q x := fun x => by
    refine Eq.trans ?_ (hflip x.1.2 (2 * x.2 - 1) x.1.1)
    simp only [Q, TwistedProduct.flip, unitInterval.coe_symm_eq]
    ring_nf
  have habs : ∀ t : unitInterval, |2 * (t : ℝ) - 1| ≤ 1 := fun t => by
    rw [abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  have hQk : ∀ x y, Q x = Q y ↔ y = x ∨ y = TwistedProduct.flip x := fun x y => by
    refine ⟨fun h => ?_, ?_⟩
    · rcases hker _ _ (habs _) (habs _) h with h | h <;>
        simp only [Prod.mk.injEq] at h <;> obtain ⟨⟨h1, h2⟩, h3⟩ := h
      · exact .inl (Prod.ext (Prod.ext h3 h1) (Subtype.ext (by linarith)))
      · refine .inr (Prod.ext (Prod.ext h3 h1) (Subtype.ext ?_))
        rw [TwistedProduct.flip, unitInterval.coe_symm_eq]
        linarith
    · rintro (rfl | rfl)
      exacts [rfl, (hQf x).symm]
  have hQs : Function.Surjective Q := fun n => by
    obtain ⟨⟨⟨σ, t⟩, v⟩, ht, rfl⟩ := hs n
    rw [abs_le] at ht
    refine ⟨((v, σ), ⟨(1 + t) / 2, by linarith [ht.1], by linarith [ht.2]⟩), ?_⟩
    simp only [Q]
    ring_nf
  have hend : ∀ z w, Q ((z, w), 0) = P ((-w, 1), z⁻¹) := fun z w => by
    rw [← hflip, neg_neg, inv_inv]
    simp [Q]
  obtain ⟨j, g, ⟨hj, hg, hd, hcov, hint, hbd, hm⟩, hjQ⟩ := exists_gluing hQ hQs hQk
  -- the free torus becomes the torus `0`
  obtain ⟨h, hh⟩ := exists_pants_perm (finRotate 3).symm
  let J : holedAnnulus 1 × Circle → N := j ∘ h.prodCongr (Homeomorph.refl Circle)
  have hJ : IsClosedEmbedding J := hj.comp (Homeomorph.isClosedEmbedding _)
  have hJr : range J = range j := (Homeomorph.surjective _).range_comp j
  have hJi : ∀ i x, J (pantsTorus i x) = j (pantsTorus ((finRotate 3).symm i) x) := fun i x =>
    congrArg j (Prod.ext (hh i x.1) rfl)
  have hT : ∀ i, j '' boundaryTorus 1 i = range (j ∘ pantsTorus i) := fun i => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨_, s⟩, ⟨u, rfl⟩, rfl⟩
      exact ⟨(u, s), rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, ⟨x.1, rfl⟩, rfl⟩
  have key : ∀ k : Fin 2, ∃ (A : Gluing) (f : Circle × Circle → range (g k)), A.1 0 0 = 2 ∧
      IsAttached J k.succ A (range (g k)) f ∧ Code.solid.Realises (range (g k)) f := fun k => by
    obtain ⟨A, hA, hA'⟩ := exists_gluing_of_slope ([1 / 2, -1 / 2].getD k 0)
    have hk : (finRotate 3).symm k.succ = k.castSucc := by fin_cases k <;> rfl
    have h1 : J ∘ pantsTorus k.succ = j ∘ pantsTorus k.castSucc := by
      rw [← hk]
      exact funext (hJi _)
    obtain ⟨f, hf, hf'⟩ := exists_isAttached_solid hJ (i := k.succ) A (hg k)
      (by rw [h1, hJr, hint, ← hT]; rfl) (by rw [h1, hbd, ← hT]; rfl) fun u => by
        rw [hm, hJi, ← hA', hk]
        rfl
    refine ⟨A, f, hA.trans ?_, hf, hf'⟩
    fin_cases k <;> norm_num
  obtain ⟨A, f, hA, hf, hf'⟩ := key 0
  obtain ⟨B, f', hB, hg, hg'⟩ := key 1
  refine ⟨A, B, J ∘ pantsTorus 0, hA, hB, ⟨J, _, _, f, f', hJ, hf, hf', hg, hg',
    hd 0 1 (by decide), ?_, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rw [hJr, ← hcov, union_assoc]
    congr 1
    ext n
    simp [Fin.exists_fin_two]
  · rintro _ ⟨⟨u, s⟩, rfl⟩
    obtain ⟨x, hx, hjx⟩ := hjQ (pantsTorus 2 (u, s))
    obtain ⟨z, w, hzw, -, -⟩ := exists_of_isPantsCoord hx
    exact ⟨(-w, z⁻¹), (hend z w).symm.trans
      ((hJi 0 (u, s)).trans (hjx.trans ((hQk _ _).2 hzw).symm)).symm⟩
  · rintro _ ⟨⟨σ, v⟩, rfl⟩
    obtain ⟨x, hx, hjx⟩ := hjQ (pantsTorus 2 (turn v⁻¹, -σ * Jordan.dir (edge v⁻¹)))
    obtain ⟨z, w, hzw, hz, hw⟩ := exists_of_isPantsCoord hx
    obtain rfl := turn_injective hz
    obtain rfl := mul_right_cancel hw
    refine ⟨_, (hJi 0 _).trans (hjx.trans (((hQk _ _).2 hzw).symm.trans ((hend _ _).trans ?_)))⟩
    rw [neg_neg, inv_inv]

end FurtherProofs.GraphManifold
