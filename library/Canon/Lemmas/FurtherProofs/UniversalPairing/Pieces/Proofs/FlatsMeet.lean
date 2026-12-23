/-
The fibre classes of the group of a three-manifold with a tree of tori.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Squares
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.EdgeFlats

/-!
# Flats that meet

The group of a three-manifold acts on the tree of a least family of tori.  Its fibre classes are the
classes of the fibres of the Seifert vertices.  They are the classes that meet two different flats:
a fibre is in the groups of all edges at its vertex, and an element that is in no fibre class is in
at most one flat.

## Main results

* `UniversalPairing.IsTorusTree.isFibreClass_iff`: the fibre classes by vertices.
* `UniversalPairing.IsTorusTree.eq_of_isFlat`: elements outside of the fibre classes.
* `UniversalPairing.IsTorusTree.isFibreClass_iff_exists_isFlat`: the fibre classes by flats.
-/

open Function SimpleGraph MulAction LowDimensionalTopology.Splitting LowDimensionalTopology.SeifertBordered
  Canon.TreeSplitting

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v x : V} {l t : X}

/-- An injective homomorphism keeps fibre classes. -/
theorem IsFibreClass.map {G H : Type*} [Group G] [Group H] {c : PowerClass H} (hc : IsFibreClass c)
    {f : H →* G} (hf : Injective f) : IsFibreClass (c.map f) where
  ne_one h := hc.ne_one (PowerClass.map_injective hf (by rw [h, PowerClass.map_mk, map_one]))
  isLarge := ((isLarge_map_iff hf).2 hc.isLarge).mono (by
    rintro _ ⟨g, hg, rfl⟩
    rw [mem_stabilizer_iff, ← PowerClass.map_smul, mem_stabilizer_iff.1 hg])

/-- The fibre class of a Seifert vertex. -/
theorem IsSeifertVertex.isFibreClass_iff (hv : IsSeifertVertex T v t)
    {c : PowerClass (stabilizer X v)} :
    IsFibreClass c ↔ c.map (stabilizer X v).subtype = .mk t := by
  obtain ⟨ε, g, r, n, α, β, e, a, hL, -, rfl, -⟩ := hv
  rw [← isFibreClass_map_equiv_iff e, isFibreClass_iff_of_bordered hL]
  refine Iff.trans (b := c = .mk (e.symm fibre)) ?_
    (PowerClass.map_injective (stabilizer X v).subtype_injective).eq_iff.symm
  rw [← (PowerClass.map_injective (f := e.toMonoidHom) e.injective).eq_iff]
  simp

/-- The fibre of a Seifert vertex is in a fibre class. -/
theorem IsSeifertVertex.isFibreClass (hv : IsSeifertVertex T v t) :
    IsFibreClass (PowerClass.mk t) := by
  have ht : t ∈ stabilizer X v := by
    obtain ⟨-, -, -, -, -, -, e, -, -, -, rfl, -⟩ := hv
    exact (e.symm fibre).2
  exact ((hv.isFibreClass_iff (c := .mk ⟨t, ht⟩)).2 rfl).map (stabilizer X v).subtype_injective

variable (hT : IsTorusTree X T)
  (hV : ∀ v, IsLatticeVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
  (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex X T v → ¬ IsKleinVertex X T w) {c : PowerClass X}
include hT hV hKK

/-- **The vertex of a class** that is not the class of a fibre: the stabiliser of the class fixes a
vertex, if a member does. -/
theorem IsTorusTree.exists_stabilizer_le (hc1 : c ≠ .mk 1)
    (hc : ∀ v t, IsSeifertVertex T v t → c ≠ .mk t) (hx : c.Meets (stabilizer X x)) :
    ∃ v : V, stabilizer X c ≤ stabilizer X v := by
  have hbdd : ∀ x ∈ {v | c.Meets (stabilizer X v)}, ∀ y ∈ {v | c.Meets (stabilizer X v)},
      T.dist x y ≤ 2 := fun x hx y hy => by
    by_contra hlt
    obtain ⟨h, ⟨h1, h2⟩, rfl⟩ := PowerClass.Meets.exists_mem_inf hx hy
    have hh : h ≠ 1 := fun e => hc1 (by rw [e])
    rcases hT.forall_eq_one_or_exists_mk_eq hV hKK (not_le.1 hlt) with h3 | ⟨v, t, hv, h3⟩
    · exact hh (h3 h h1 h2)
    · exact hc v t hv (h3 h hh h1 h2)
  obtain ⟨v, hv⟩ := exists_fixed_of_bounded (G := stabilizer X c) hT.isTree
    (fun g _ _ h => hT.smul_adj (g : X) h) (fun g _ _ h => hT.smul_ne (g : X) h) ⟨x, hx⟩ hbdd
    fun g x hx => by
      have := (PowerClass.meets_stabilizer_smul (c := c) (v := x) (g : X)).2 hx
      rwa [mem_stabilizer_iff.1 g.2] at this
  exact ⟨v, fun g hg => hv ⟨g, hg⟩⟩

/-- **The fibre classes** of a group with a tree of tori are those of the fibres of the Seifert
vertices. -/
theorem IsTorusTree.isFibreClass_iff :
    IsFibreClass c ↔ ∃ v t, IsSeifertVertex T v t ∧ c = .mk t := by
  constructor
  · intro hc
    by_contra! h
    obtain ⟨x, hx⟩ := hc.exists_meets hT.isCommutativeTree
    obtain ⟨v, hv⟩ := hT.exists_stabilizer_le hV hKK hc.ne_one h hx
    obtain ⟨l, rfl⟩ := PowerClass.mk_surjective c
    -- the class in the group of the vertex
    have hinj := (stabilizer X v).subtype_injective
    have hc' : IsFibreClass (PowerClass.mk (⟨l, hv (PowerClass.mem_stabilizer_self l)⟩ :
        stabilizer X v)) := by
      refine ⟨fun e => hc.ne_one (congrArg (PowerClass.map (stabilizer X v).subtype) e), ?_⟩
      rw [← isLarge_map_iff hinj]
      refine hc.isLarge.mono fun g hg => ⟨⟨g, hv hg⟩, ?_, rfl⟩
      exact PowerClass.map_injective hinj ((PowerClass.map_smul _ _ _).trans hg)
    rcases hV v with h' | ⟨t, h'⟩ | h'
    · exact h'.isEmpty_fibreClass.false ⟨_, hc'⟩
    · exact h v t h' (h'.isFibreClass_iff.1 hc')
    · exact (h'.isEmpty_fibreClass hT).false ⟨_, hc'⟩
  · rintro ⟨v, t, hv, rfl⟩
    exact hv.isFibreClass

/-- **An element outside of all fibre classes is in at most one flat.** -/
theorem IsTorusTree.eq_of_isFlat (hl : l ≠ 1)
    (hlt : ∀ v t, IsSeifertVertex T v t → PowerClass.mk l ≠ .mk t) {P Q : Subgroup X}
    (hP : IsFlat P) (hQ : IsFlat Q) (hlP : l ∈ P) (hlQ : l ∈ Q) : P = Q := by
  have hcomm := hT.isCommutativeTree.commute
  have hle : ∀ {P : Subgroup X}, IsFlat P → l ∈ P → P ≤ Subgroup.centralizer {l} :=
    fun hP h x hx => Subgroup.mem_centralizer_singleton_iff.2 (hP.commute hx h).eq
  by_cases hx : ∃ x : V, (PowerClass.mk l).Meets (stabilizer X x)
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨v, hv⟩ := hT.exists_stabilizer_le hV hKK (fun h => hl
      (hT.torsionFree l (isOfFinOrder_iff_zpow_eq_one.2 (PowerClass.mk_eq_mk_one.1 h)))) hlt hx
    have hZ : Subgroup.centralizer {l} ≤ stabilizer X v := fun g hg => hv <| by
      rw [mem_stabilizer_iff, PowerClass.smul_mk, Subgroup.mem_centralizer_singleton_iff.1 hg,
        mul_inv_cancel_right]
    have hPv := (hle hP hlP).trans hZ
    have hQv := (hle hQ hlQ).trans hZ
    rcases hV v with h | ⟨t, h⟩ | h
    · obtain ⟨w, hw, hPw⟩ := h.exists_adj hT hPv (fun a ha b hb => hP.commute ha hb) hP.not_isCyclic
      obtain ⟨w', hw', hQw⟩ := h.exists_adj hT hQv (fun a ha b hb => hQ.commute ha hb)
        hQ.not_isCyclic
      obtain rfl := h.eq_of_smul_eq hw hw' hl (hPv hlP) (hPw l hlP) (hQw l hlQ)
      exact hP.eq_of_commute hQ fun p hp q hq =>
        hcomm hw p q (hPv hp) (hPw p hp) (hQv hq) (hQw q hq)
    · exact h.eq_of_isFlat hT hl (hlt v t h) hZ hP hQ hlP hlQ
    · obtain ⟨-, b, -, hb, -⟩ := id h
      exact hP.eq_of_commute hQ fun p hp q hq => hcomm hb p q (hPv hp)
        (h.smul_eq_of_isFlat hT hP hPv hb hp) (hQv hq) (h.smul_eq_of_isFlat hT hQ hQv hb hq)
  · -- a translation
    have hadj : PreservesAdj X T := fun g _ _ h => hT.smul_adj g h
    have hhor : (PowerClass.mk l).IsHorizontal V := fun x h => hx ⟨x, h⟩
    obtain ⟨γ, hγ, -, hmove⟩ := hhor.exists_translation hT.isTree hadj
    choose s hs using fun z : Subgroup.centralizer {l} =>
      hmove z (Subgroup.mem_centralizer_singleton_iff.1 z.2)
    let φ : Subgroup.centralizer {l} →* Multiplicative ℤ := MonoidHom.mk' (fun z => .ofAdd (s z))
      fun y z => by
        have e : ((y * z : Subgroup.centralizer {l}) : X) • γ 0 = (y : X) • (z : X) • γ 0 :=
          mul_smul _ _ _
        rw [hs, hs, hs] at e
        have := hγ.injective e
        exact congrArg Multiplicative.ofAdd (by omega : s (y * z) = s y + s z)
    have hφ : ∀ {a}, φ a = 1 → ∀ i, (a : X) • γ i = γ i := fun {a} ha i => by
      rw [hs, show s a = 0 from ha, add_zero]
    refine IsFlat.eq_of_hom hT.torsionFree φ (fun a b ha hb => Subtype.ext ?_)
      (fun a b ha hb ha1 hb1 => ?_) hP hQ (hle hP hlP) (hle hQ hlQ)
    · exact commute_of_fix_two hT.isTree hadj hcomm (hγ.injective.ne zero_ne_one) (hφ ha 0)
        (hφ ha 1) (hφ hb 0) (hφ hb 1)
    · have h1 : ∀ {a : Subgroup.centralizer {l}}, a ≠ 1 → (a : X) ≠ 1 := fun h h' =>
        h (Subtype.ext h')
      rcases hT.forall_eq_one_or_exists_mk_eq hV hKK (hγ 0 3).ge with h | ⟨v, t, -, h⟩
      · exact absurd (h a (hφ ha 0) (hφ ha 3)) (h1 ha1)
      · exact (h a (h1 ha1) (hφ ha 0) (hφ ha 3)).trans (h b (h1 hb1) (hφ hb 0) (hφ hb 3)).symm

/-- **The fibre of a Seifert vertex meets two flats**: the groups of two edges at the vertex. -/
theorem IsTorusTree.exists_isFlat (hv : IsSeifertVertex T v t) :
    ∃ P Q : Subgroup X, IsFlat P ∧ IsFlat Q ∧ P ≠ Q ∧
      (PowerClass.mk t).Meets P ∧ (PowerClass.mk t).Meets Q := by
  obtain ⟨ε, γ, r, n, α, β, e, a, hL, -, rfl, hadj, hper, -⟩ := id hv
  let j : Fin n := ⟨0, hL.bordered⟩
  have hmem : ∀ k : stabilizer X v, (e.symm fibre : X) • (k : X) • a j = (k : X) • a j := by
    intro k
    have h : e (k⁻¹ * e.symm fibre * k) ∈ peripheralSubgroup j := by
      have h := conj_fibre_bordered (e k)⁻¹
      rw [inv_inv] at h
      rw [map_mul, map_mul, map_inv, e.apply_symm_apply, h]
      exact mem_peripheralSubgroup.2 ⟨0, _, by rw [zpow_zero, one_mul]⟩
    have h' := (hper j _).2 h
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, Subgroup.coe_inv,
      inv_smul_eq_iff] at h'
  obtain ⟨k, hk⟩ : ∃ k : stabilizer X v, (k : X) • a j ≠ a j := by
    by_contra! h
    obtain ⟨x, y, hxy⟩ := hL.exists_not_commute_sq (β := β)
    have key : ∀ x y : stabilizer X v, Commute x y := fun x y => Subtype.ext
      (hT.isCommutativeTree.commute (hadj j) _ _ x.2 (h x) y.2 (h y))
    exact hxy (by simpa using (key (e.symm (x * x)) (e.symm (y * y))).map e)
  have hk' : T.Adj v ((k : X) • a j) := by
    simpa [mem_stabilizer_iff.1 k.2] using hT.smul_adj (k : X) (hadj j)
  refine ⟨_, _, hT.isFlat hV hKK (hadj j), hT.isFlat hV hKK hk', fun h => ?_,
    ⟨_, ⟨(e.symm fibre).2, ?_⟩, rfl⟩, ⟨_, ⟨(e.symm fibre).2, hmem k⟩, rfl⟩⟩
  · obtain ⟨g, hg, hg', hne⟩ := hT.exists_mk_ne (hadj j) (.mk (e.symm fibre : X))
    exact hne (hv.mk_eq_mk (hadj j) hk' (Ne.symm hk) hg hg'.1 hg'.2 (h.le hg').2)
  · simpa using hmem 1

/-- **The fibre classes by flats**: those that meet two flats. -/
theorem IsTorusTree.isFibreClass_iff_exists_isFlat (hc : c ≠ .mk 1) :
    IsFibreClass c ↔ ∃ P Q : Subgroup X, IsFlat P ∧ IsFlat Q ∧ P ≠ Q ∧ c.Meets P ∧ c.Meets Q := by
  rw [hT.isFibreClass_iff hV hKK]
  constructor
  · rintro ⟨v, t, hv, rfl⟩
    exact hT.exists_isFlat hV hKK hv
  · rintro ⟨P, Q, hP, hQ, hne, hcP, hcQ⟩
    by_contra! h
    obtain ⟨l, ⟨hlP, hlQ⟩, rfl⟩ := PowerClass.Meets.exists_mem_inf hcP hcQ
    exact hne (hT.eq_of_isFlat hV hKK (fun e => hc (by rw [e])) h hP hQ hlP hlQ)

end UniversalPairing
