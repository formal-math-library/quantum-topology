/-
The sign of a coloured gl₃ foam and that of the foam of Khovanov that it becomes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmbeddedHeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovImageColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.SingularSense

/-!
# Signs of `gl₃` foams and of Khovanov's foams

Half an Euler characteristic and the negative singular curves give the sign of a colouring in
Khovanov's evaluation.  For a closed coloured `gl₃` foam in space this is the sign in the evaluation
of Robert and Wagner, up to a sign that is the same for all colourings.

## Main definitions

* `GlFoam.Foam.signShift`: the exponent of that sign.

## Main results

* `GlFoam.Colouring.neg_one_zpow_sign`: the comparison for one colouring.
* `GlFoam.Foam.sum_colouring_eq_colourSum`: the sums over all colourings.
-/

namespace GlFoam

open Triangulation

variable {F : Foam ((ℝ × ℝ) × ℝ)} {T : ℕ} {e : Fin T ≃ {t // F.thinSign t ≠ 0}}

namespace Foam

/-- The thin facets at a singular side. -/
theorem IsSingularSide.isThinBinding {d : F.Side} (hd : F.IsSingularSide d) :
    F.IsThinBinding d := by
  have h1 : F.thickness (F.facet d.1) = F.thickness (F.facet (F.prev d).1) +
    F.thickness (F.facet (F.prev (F.prev d)).1) := F.flow d hd.1
  have h2 := F.thickness_pos (F.facet (F.prev d).1)
  have h3 := F.thickness_pos (F.facet (F.prev (F.prev d)).1)
  have h4 := hd.2
  refine ⟨hd.1, ?_, ?_, ?_⟩ <;> unfold thinSign
  · simp [h4]
  · rw [if_pos (by omega)]
  · rw [if_pos (by omega)]

theorem isThinBinding_iff {d : F.Side} : F.IsThinBinding d ↔ F.IsSingularSide d := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => h.isThinBinding⟩
  have := h.2.1
  unfold thinSign at this
  split_ifs at this with h1 h2
  exact h2

/-- The singular curves of the thin triangles are those of the foam without its facets of thickness
three. -/
theorem exists_singularCurve_equiv (h3 : ∀ f, F.thickness f ≤ 3) :
    ∃ Ψ : KhovanovFoam.SingularCurve (F.thinVertex e) ≃ F.SingularClass, ∀ x d,
      edge F.vertex d.1 = edge F.vertex (thinSide e x.1) → Ψ (Quot.mk _ x) = Quot.mk _ d := by
  choose f hf hfe using fun x : {x // IsBinding (F.thinVertex e) x} =>
    (isBinding_thinVertex_iff e h3 x.1).1 x.2
  choose g hg using fun d : {d // F.IsSingularSide d} =>
    exists_thinSide e (s := d.1) (by rw [d.2.isThinBinding.2.1]; norm_num)
  have hgb : ∀ d, IsBinding (F.thinVertex e) (g d) := fun d =>
    (isBinding_thinVertex_iff e h3 _).2 ⟨d.1, d.2.isThinBinding, by rw [hg]⟩
  have same : ∀ {d d' : {d // F.IsSingularSide d}}, edge F.vertex d.1 = edge F.vertex d'.1 →
      (Quot.mk _ d : F.SingularClass) = Quot.mk _ d' := fun {d d'} h =>
    Quot.sound ⟨tail F.vertex d.1, Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have same' : ∀ {x x' : {x // IsBinding (F.thinVertex e) x}},
      edge F.vertex (thinSide e x.1) = edge F.vertex (thinSide e x'.1) →
      (Quot.mk _ x : KhovanovFoam.SingularCurve (F.thinVertex e)) = Quot.mk _ x' :=
    fun {x x'} h => Quot.sound ⟨tail F.vertex (thinSide e x.1), by
      rw [edge_thinVertex]; exact Sym2.mem_mk_left _ _, by
      rw [edge_thinVertex, ← h]; exact Sym2.mem_mk_left _ _⟩
  refine ⟨⟨Quot.lift (fun x => Quot.mk _ ⟨f x, isThinBinding_iff.1 (hf x)⟩) ?_,
    Quot.lift (fun d => Quot.mk _ ⟨g d, hgb d⟩) ?_, fun q => Quot.inductionOn q fun x => same' ?_,
    fun q => Quot.inductionOn q fun d => same ?_⟩, fun x d h => same ?_⟩
  · rintro x y ⟨v, hx, hy⟩
    rw [edge_thinVertex] at hx hy
    exact Quot.sound ⟨v, by simpa only [hfe] using hx, by simpa only [hfe] using hy⟩
  · rintro d d' ⟨v, hx, hy⟩
    refine Quot.sound ⟨v, ?_, ?_⟩
    · rw [edge_thinVertex, hg]
      exact hx
    · rw [edge_thinVertex, hg]
      exact hy
  · simp only [hfe]
    exact h.symm
  · simp only [hg, hfe]
  · simp only [hfe, hg]

/-- The thin sides along a singular edge run the way the thin sides of the foam do. -/
theorem ends_thinVertex_of_edge_eq {d : F.Side} (hd : F.IsThinBinding d) {x : Fin T × Fin 3}
    (h : edge F.vertex (thinSide e x) = edge F.vertex d) :
    tail (F.thinVertex e) x = head F.vertex d ∧ head (F.thinVertex e) x = tail F.vertex d := by
  obtain ⟨a1, a2, a3, a4⟩ := ends_of_thick hd.1
  obtain ⟨ht, w0, w1, w2⟩ := hd
  have hm := mem_sidesAlong.2 h
  rw [(sidesAlong_of_binding ht.1).2.2.2] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rw [(ends_thinVertex e x).1, (ends_thinVertex e x).2, dirTail, dirHead]
  rcases hm with h | h | h <;> rw [h] <;> simp [*]

/-- The third corner of a thin triangle over a side. -/
theorem apex_thinVertex (x : Fin T × Fin 3) :
    F.thinVertex e x.1 (x.2 + 2) = F.apex (thinSide e x) := by
  unfold thinVertex IsUnitCycle.orientedVertex apex thinSide IsUnitCycle.underlyingSide
  dsimp only
  split_ifs with h
  · rfl
  · rw [(by decide : ∀ k : Fin 3, -(k + 2) = -k - 1 + 2) x.2]

/-- The turns around a singular edge. -/
theorem isTurn_thinVertex_iff {d : F.Side} (hd : F.IsThinBinding d) {x x' x'' : Fin T × Fin 3}
    (hx : edge F.vertex (thinSide e x) = edge F.vertex d)
    (hx' : edge F.vertex (thinSide e x') = edge F.vertex d)
    (hx'' : edge F.vertex (thinSide e x'') = edge F.vertex d) :
    KhovanovFoam.IsTurn (F.thinVertex e) x x' x'' ↔
      RightHandOrder (tail F.vertex d - head F.vertex d) (F.apex (thinSide e x) - head F.vertex d)
        (F.apex (thinSide e x'') - head F.vertex d) (F.apex (thinSide e x') - head F.vertex d) := by
  unfold KhovanovFoam.IsTurn KhovanovFoam.inward LeftHandOrder
  rw [edge_thinVertex, edge_thinVertex, edge_thinVertex, (ends_thinVertex_of_edge_eq hd hx).1,
    (ends_thinVertex_of_edge_eq hd hx).2, (ends_thinVertex_of_edge_eq hd hx').1,
    (ends_thinVertex_of_edge_eq hd hx'').1, apex_thinVertex, apex_thinVertex, apex_thinVertex]
  exact ⟨fun h => h.2.2, fun h => ⟨hx'.trans hx.symm, hx''.trans hx.symm, h⟩⟩

end Foam

open Foam

namespace Colouring

variable (c : Colouring 3 F)

/-- Along the edge of a singular side the colours follow each other negatively when the side is not
positive. -/
theorem exists_isTurn_iff (he : F.IsEmbedded id) {d : F.Side} (hd : F.IsSingularSide d) :
    (∃ x x' x'', edge F.vertex (thinSide e x) = edge F.vertex d ∧
      KhovanovFoam.IsTurn (F.thinVertex e) x x' x'' ∧ c.thinColour (e x.1) = 0 ∧
        c.thinColour (e x'.1) = 2 ∧ c.thinColour (e x''.1) = 1) ↔ ¬ c.IsPositiveTriple d := by
  have hd' := hd.isThinBinding
  have hhand : RightHandOrder (tail F.vertex d - head F.vertex d) (F.apex d - head F.vertex d)
    (F.apex (F.prev d) - head F.vertex d) (F.apex (F.prev (F.prev d)) - head F.vertex d) :=
    he.2.2.2 d hd.1
  have hi := (c.pigments_eq_of_thinSign _).1 hd'.2.2.1
  have hj := (c.pigments_eq_of_thinSign _).1 hd'.2.2.2
  have hk := (c.pigments_eq_of_thinSign _).2 hd'.2.1
  set i := c.thinColour (F.prev d).1
  set j := c.thinColour (F.prev (F.prev d)).1
  set k := c.thinColour d.1 with hkd
  have hij : i ≠ j := fun h => Finset.disjoint_left.1 (c.disjoint_pigments_thin hd.1)
    (hi ▸ Finset.mem_singleton_self i) (hj ▸ Finset.mem_singleton.2 h)
  have hki : k ≠ i ∧ k ≠ j := by
    have h1 := (c.mem_pigments_thick hd.1 k).not.1 (by simp [hk])
    simpa [hi, hj] using h1
  have hpos : c.IsPositiveTriple d ↔ i = j + 1 := by
    constructor
    · rintro ⟨⟨a, ha⟩, -⟩
      have h4 := ha.2.1
      have h5 := ha.2.2
      rw [hj, Finset.mem_singleton] at h4
      rw [hi, Finset.mem_singleton] at h5
      rw [← h4, h5]
    · exact fun h => ⟨⟨j, hd.1, by simp [hj], by simp [hi, h]⟩, (c.isSingularSide_iff.1 hd).2⟩
  rw [hpos]
  constructor
  · rintro ⟨x, x', x'', hx, hturn, e0, e2, e1⟩ hpos
    have hx' : edge F.vertex (thinSide e x') = edge F.vertex d := by
      rw [← edge_thinVertex, hturn.1, edge_thinVertex, hx]
    have hx'' : edge F.vertex (thinSide e x'') = edge F.vertex d := by
      rw [← edge_thinVertex, hturn.2.1, edge_thinVertex, hx]
    rw [isTurn_thinVertex_iff hd' hx hx' hx''] at hturn
    have hm : ∀ x, edge F.vertex (thinSide e x) = edge F.vertex d →
        thinSide e x = d ∧ c.thinColour (e x.1) = k ∨
          thinSide e x = F.prev d ∧ c.thinColour (e x.1) = i ∨
            thinSide e x = F.prev (F.prev d) ∧ c.thinColour (e x.1) = j := fun x h => by
      have := mem_sidesAlong.2 h
      rw [(sidesAlong_of_binding hd.1.1).2.2.2] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.imp (fun h => ⟨h, congrArg (fun s : F.Side => c.thinColour s.1) h⟩)
        (Or.imp (fun h => ⟨h, congrArg (fun s : F.Side => c.thinColour s.1) h⟩)
          fun h => ⟨h, congrArg (fun s : F.Side => c.thinColour s.1) h⟩)
    rcases hm x hx with ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩ <;>
      rcases hm x' hx' with ⟨h', hk'⟩ | ⟨h', hk'⟩ | ⟨h', hk'⟩ <;>
      rcases hm x'' hx'' with ⟨h'', hk''⟩ | ⟨h'', hk''⟩ | ⟨h'', hk''⟩ <;>
      first
      | omega
      | (rw [h, h', h''] at hturn
         first
         | exact not_rightHandOrder_swap hhand hturn
         | exact not_rightHandOrder_swap hhand hturn.rotate
         | exact not_rightHandOrder_swap hhand hturn.rotate.rotate)
  · intro hne
    obtain ⟨y0, hy0⟩ := exists_thinSide e (s := d) (by rw [hd'.2.1]; norm_num)
    obtain ⟨y1, hy1⟩ := exists_thinSide e (s := F.prev d) (by rw [hd'.2.2.1]; norm_num)
    obtain ⟨y2, hy2⟩ := exists_thinSide e (s := F.prev (F.prev d)) (by rw [hd'.2.2.2]; norm_num)
    have e0 : edge F.vertex (thinSide e y0) = edge F.vertex d := by rw [hy0]
    have e1 : edge F.vertex (thinSide e y1) = edge F.vertex d := by
      rw [hy1, edge_prev hd.1.1]
    have e2 : edge F.vertex (thinSide e y2) = edge F.vertex d := by
      rw [hy2, edge_prev (isBinding_prev hd.1.1), edge_prev hd.1.1]
    have c0 : c.thinColour (e y0.1) = k := congrArg (fun s : F.Side => c.thinColour s.1) hy0
    have c1 : c.thinColour (e y1.1) = i := congrArg (fun s : F.Side => c.thinColour s.1) hy1
    have c2 : c.thinColour (e y2.1) = j := congrArg (fun s : F.Side => c.thinColour s.1) hy2
    replace hhand : RightHandOrder (tail F.vertex d - head F.vertex d)
        (F.apex (thinSide e y0) - head F.vertex d) (F.apex (thinSide e y1) - head F.vertex d)
        (F.apex (thinSide e y2) - head F.vertex d) := by rwa [hy0, hy1, hy2]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with h | h | h
    · exact ⟨y2, y1, y0, e2, (isTurn_thinVertex_iff hd' e2 e1 e0).2 hhand.rotate.rotate, by omega,
        by omega, by omega⟩
    · exact ⟨y1, y0, y2, e1, (isTurn_thinVertex_iff hd' e1 e0 e2).2 hhand.rotate, by omega,
        by omega, by omega⟩
    · exact ⟨y0, y2, y1, e0, (isTurn_thinVertex_iff hd' e0 e2 e1).2 hhand, by omega, by omega,
        by omega⟩

/-- The singular curves are negative or positive. -/
theorem card_isNegative_add (he : F.IsEmbedded id) (hF : F.IsClosed) (h3 : ∀ f, F.thickness f ≤ 3) :
    Nat.card {C // KhovanovFoam.IsNegative (F.thinVertex e) (fun t => c.thinColour (e t).1) C} +
        c.positiveTripleCount = Nat.card (KhovanovFoam.SingularCurve (F.thinVertex e)) := by
  classical
  obtain ⟨Ψ, hΨ⟩ := exists_singularCurve_equiv (e := e) h3
  have same : ∀ {d d' : {d // F.IsSingularSide d}},
      (Quot.mk _ d : F.SingularClass) = Quot.mk _ d' →
        (c.IsPositiveTriple d.1 ↔ c.IsPositiveTriple d'.1) := fun {d d'} h =>
    iff_of_eq (congrArg (Quot.lift (fun d : {d // F.IsSingularSide d} => c.IsPositiveTriple d.1)
      fun x y ⟨v, hx, hy⟩ => propext (isPositiveTriple_iff_of_mem_edge hF x.2 y.2 hx hy)) h)
  have key : ∀ C, KhovanovFoam.IsNegative (F.thinVertex e) (fun t => c.thinColour (e t).1) C ↔
      ¬ ∃ d, Quot.mk _ d = Ψ C ∧ c.IsPositiveTriple d.1 := by
    intro C
    refine Quot.inductionOn C fun x => ?_
    obtain ⟨d, hd, hde⟩ := (isBinding_thinVertex_iff e h3 x.1).1 x.2
    rw [isThinBinding_iff] at hd
    have hx := hΨ x ⟨d, hd⟩ hde
    constructor
    · rintro ⟨y, y', y'', hy, hturn, hk⟩ ⟨d', hd', hpos⟩
      obtain ⟨r, hr, hre⟩ := (isBinding_thinVertex_iff e h3 y.1).1 y.2
      rw [isThinBinding_iff] at hr
      refine (c.exists_isTurn_iff he hr).1 ⟨y, y', y'', hre.symm, hturn, hk⟩ ?_
      exact (same (hd'.trans ((congrArg Ψ hy).symm.trans (hΨ y ⟨r, hr⟩ hre)))).1 hpos
    · intro h
      obtain ⟨y, y', y'', hy, hturn, hk⟩ := (c.exists_isTurn_iff he hd).2
        fun hp => h ⟨⟨d, hd⟩, hx.symm, hp⟩
      have hb := (isBinding_thinVertex_iff e h3 y).2 ⟨d, hd.isThinBinding, hy.symm⟩
      exact ⟨⟨y, hb⟩, y', y'', Ψ.injective ((hΨ ⟨y, hb⟩ ⟨d, hd⟩ hy.symm).trans hx.symm), hturn, hk⟩
  have hpos : c.positiveTripleCount =
      Nat.card {C // ∃ d, Quot.mk _ d = Ψ C ∧ c.IsPositiveTriple d.1} := by
    rw [c.positiveTripleCount_eq_card hF]
    exact Nat.card_congr (Ψ.subtypeEquiv fun C => Iff.rfl).symm
  rw [hpos, Nat.card_congr (Equiv.subtypeEquivRight key), add_comm, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

end Colouring

/-- The exponent of the sign by which the evaluation of a closed foam differs from that of the foam
of Khovanov that it becomes: the Euler characteristic of the facets of thickness three, plus the
number of the singular curves. -/
noncomputable def Foam.signShift (F : Foam ((ℝ × ℝ) × ℝ)) {T : ℕ}
    (e : Fin T ≃ {t // F.thinSign t ≠ 0}) : ℤ :=
  eulerChar F.vertex (Colouring.fullPart (F := F)) +
    Nat.card (KhovanovFoam.SingularCurve (F.thinVertex e))

namespace Colouring

variable (c : Colouring 3 F)

/-- **The sign of a coloured foam** in terms of that of the foam of Khovanov that it becomes. -/
theorem neg_one_zpow_sign (he : F.IsEmbedded id) (hF : F.IsClosed) (h3 : ∀ f, F.thickness f ≤ 3)
    {K : Type*} [Field K] : (-1 : K) ^ c.sign = (-1) ^ F.signShift e * (-1) ^
      (eulerChar (F.thinVertex e) (KhovanovFoam.pairSurface (fun t => c.thinColour (e t)) 0 2) / 2 +
        Nat.card {C // KhovanovFoam.IsNegative (F.thinVertex e)
          (fun t => c.thinColour (e t)) C}) := by
  choose η hη using he.exists_isLowerHeight hF c
  have h1 := c.sign_emod_two hF hη
  have h2 := c.card_isNegative_add (e := e) he hF h3
  rw [← zpow_add₀ (by simp), c.eulerChar_pairSurface e (by decide), Foam.signShift, ← h2]
  have hpar : ∀ m n : ℤ, m % 2 = n % 2 → (-1 : K) ^ m = (-1) ^ n := fun m n h => by
    rw [← sub_add_cancel m n, zpow_add₀ (by simp), Even.neg_one_zpow (by
      rw [Int.even_iff]; omega), one_mul]
  refine hpar _ _ ?_
  push_cast
  omega

/-- The summand of a colouring with dots on the thin triangles. -/
theorem zpow_sign_mul_div (he : F.IsEmbedded id) (hF : F.IsClosed) (h3 : ∀ f, F.thickness f ≤ 3)
    (m : Fin T → ℕ) :
    (-1) ^ c.sign * ((∏ t, KhovanovFoam.PreFoam.root (c.thinColour (e t)) ^ m t) / c.denominator) =
      (-1) ^ F.signShift e *
        KhovanovFoam.colourValue (F.thinVertex e) m fun t => c.thinColour (e t) := by
  have hp : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2) = {(0, 1), (0, 2), (1, 2)} := by
    decide
  rw [c.neg_one_zpow_sign he hF h3, KhovanovFoam.colourValue, denominator, hp,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    c.eulerChar_pairSurface e (by decide), c.eulerChar_pairSurface e (by decide),
    c.eulerChar_pairSurface e (by decide)]
  simp only [map_sub, KhovanovFoam.PreFoam.root]
  ring

end Colouring

/-- **The sum over the colourings of a closed foam**, with dots on its thin triangles, is up to sign
that over the colourings of the foam of Khovanov that it becomes. -/
theorem Foam.sum_colouring_eq_colourSum (he : F.IsEmbedded id) (hF : F.IsClosed)
    (h3 : ∀ f, F.thickness f ≤ 3) (m : Fin T → ℕ) :
    ∑ c : Colouring 3 F, (-1) ^ c.sign *
        ((∏ t, KhovanovFoam.PreFoam.root (c.thinColour (e t)) ^ m t) / c.denominator) =
      (-1) ^ F.signShift e * KhovanovFoam.colourSum (F.thinVertex e) m := by
  classical
  simp only [fun c : Colouring 3 F => c.zpow_sign_mul_div (e := e) he hF h3 m]
  rw [← Finset.mul_sum, KhovanovFoam.colourSum, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_subtype (p := KhovanovFoam.IsColouring (F.thinVertex e)) _ (by simp)]
  exact Fintype.sum_equiv (Colouring.thinColouringEquiv e h3) _ _ fun c => rfl

end GlFoam
