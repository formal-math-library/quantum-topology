import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.FoamCategories.Kirby.PolGraded

/-!
# The polynomial representation as a functor of cables of the unknot

Hogancamp, Rose and Wedrich identify the Khovanov homology of cables of the unknot of framing `0`
with the polynomial representation: it is in homological degree `0` and the monomial of a set `s`
of the parallels of `q^t cⁿ` has the degree `2 |s| - n + t`.  The representation so graded is a
multilinear functor of one variable.  Its bidegrees are those that `KirbyColour.cableDegree`
sends to the degrees `(0, 2 |s| - n)` of an unlink, without any offset.

## Main definitions

* `FoamCat.KirbyColour.unknotFunctor`: the graded functor.

## Main results

* `FoamCat.KirbyColour.finrank_unknotFunctor`: its graded dimension at `q^t cⁿ` is
  `q^t (q + q⁻¹)ⁿ`.
-/

noncomputable section

open CategoryTheory LaurentPolynomial
open scoped Manifold

namespace FoamCat.KirbyColour

variable {k : Type} [CommRing k]

/-- The degree of the monomial of `x` in the value at `q^t cⁿ`. -/
abbrev monomialDegree {n : ℕ} (t : ℤ) (x : Fin n → Bool) : ℤ :=
  2 * (Kirby.Pol.weight x : ℤ) - n + t

/-- The vectors of degree `d` in the value of the polynomial representation at a shifted tensor
power. -/
def polPart (X : ShiftedDottedTL k) (d : ℤ) : Submodule k ((DottedTL.pol k).obj X.1) :=
  ⨅ (t : ℤ) (n : ℕ) (h : X = ShiftedDottedTL.obj k t n) (x : Fin n → Bool)
    (_ : monomialDegree t x ≠ d),
    LinearMap.ker ((LinearMap.proj x).comp ((DottedTL.flat n).comp
      ((DottedTL.pol k).map (eqToHom (congrArg (·.1) h))).hom))

/-- A vector has degree `d` when its monomials have. -/
theorem mem_polPart_obj {t : ℤ} {n : ℕ} {d : ℤ}
    {F : (DottedTL.pol k).obj (DottedTL.obj k n)} :
    F ∈ polPart (ShiftedDottedTL.obj k t n) d ↔
      ∀ x, DottedTL.flat n F x ≠ 0 → monomialDegree t x = d := by
  simp only [polPart, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearMap.proj_apply]
  constructor
  · intro h x hx
    by_contra hd
    have := h t n rfl x hd
    rw [eqToHom_refl, CategoryTheory.Functor.map_id] at this
    exact hx this
  · intro h t' n' e x hd
    obtain rfl : t = t' := congrArg (·.2) e
    obtain rfl : n = n' := by
      simpa [DottedTL.obj, DottedTL.word] using
        congrArg (fun Y : DottedTL k => Y.1.length) (congrArg (·.1) e)
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    by_contra hx
    exact hd (h x hx)

/-- Every shifted tensor power is one of the standard ones. -/
theorem exists_obj_eq (X : ShiftedDottedTL k) :
    ∃ t n, X = ShiftedDottedTL.obj k t n :=
  ⟨X.2, X.1.1.length, Prod.ext
    (Subtype.ext (DottedTL.eq_of_length_eq (by simp [DottedTL.obj, DottedTL.word]))) rfl⟩

/-- Morphisms keep the degree. -/
theorem map_mem_polPart {X Y : ShiftedDottedTL k} (f : X ⟶ Y) {d : ℤ}
    {F : (DottedTL.pol k).obj X.1} (hF : F ∈ polPart X d) :
    (DottedTL.pol k).map f.1 F ∈ polPart Y d := by
  obtain ⟨t, n, rfl⟩ := exists_obj_eq X
  obtain ⟨s, m, rfl⟩ := exists_obj_eq Y
  rw [mem_polPart_obj] at hF ⊢
  intro y hy
  have := ShiftedDottedTL.weight_of_flat_ne_zero f F (d - t) (fun x hx => ?_) y hy
  · simp only [monomialDegree]
    omega
  · have := hF x hx
    simp only [monomialDegree] at this
    omega

/-- The vectors of a bidegree: those of the quantum degree in homological degree `0`. -/
def unknotPart (X : ShiftedDottedTL k) (p : ℤ × ℤ) : Submodule k ((DottedTL.pol k).obj X.1) :=
  if p.1 = 0 then polPart X p.2 else ⊥

/-- Morphisms keep the bidegree. -/
theorem map_mem_unknotPart {X Y : ShiftedDottedTL k} (f : X ⟶ Y) {p : ℤ × ℤ}
    {F : (DottedTL.pol k).obj X.1} (hF : F ∈ unknotPart X p) :
    (DottedTL.pol k).map f.1 F ∈ unknotPart Y p := by
  unfold unknotPart at hF ⊢
  split_ifs at hF ⊢ with hp
  · exact map_mem_polPart f hF
  · rw [(Submodule.mem_bot k).1 hF, map_zero]
    exact Submodule.zero_mem _

/-- The map of a morphism in a bidegree. -/
def unknotMap {X Y : ShiftedDottedTL k} (f : X ⟶ Y) (p : ℤ × ℤ) :
    ModuleCat.of k (unknotPart X p) ⟶ ModuleCat.of k (unknotPart Y p) :=
  ModuleCat.ofHom (((DottedTL.pol k).map f.1).hom.restrict fun _ hF => map_mem_unknotPart f hF)

/-- **The polynomial representation graded as the homology of the cables of an unknot of framing
`0`.** -/
def unknotFunctor : MultilinearFunctor k 1 where
  toFunctor :=
    { obj := fun X p => ModuleCat.of k (unknotPart (X 0) p)
      map := fun f p => unknotMap (f 0) p
      map_id := fun X => funext fun p => by
        ext F
        exact ConcreteCategory.congr_hom ((DottedTL.pol k).map_id _) F.1
      map_comp := fun f g => funext fun p => by
        ext F
        exact ConcreteCategory.congr_hom ((DottedTL.pol k).map_comp _ _) F.1 }
  map_smul_add i X A B c f g p := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ModuleCat.hom_ext (LinearMap.ext fun F => Subtype.ext ?_)
    change (DottedTL.pol k).map (c • f + g).1 F.1 =
      c • (DottedTL.pol k).map f.1 F.1 + (DottedTL.pol k).map g.1 F.1
    rw [show (c • f + g).1 = c • f.1 + g.1 from rfl, Functor.map_add, Functor.map_smul]
    rfl

/-- The functor acts as the polynomial representation. -/
theorem unknotFunctor_map_apply {X Y : Fin 1 → ShiftedDottedTL k} (f : X ⟶ Y) (p : ℤ × ℤ)
    (F : unknotPart (X 0) p) :
    (((unknotFunctor (k := k)).toFunctor.map f p).hom F).1 =
      (DottedTL.pol k).map (f 0).1 F.1 :=
  rfl

/-- The value at `q^t cⁿ` in the bidegree `(0, j)` is free on the monomials of degree `j`. -/
theorem nonempty_unknotPart_equiv (t : ℤ) (n : ℕ) (j : ℤ) :
    Nonempty (unknotPart (ShiftedDottedTL.obj k t n) (0, j) ≃ₗ[k]
      ({x : Fin n → Bool // monomialDegree t x = j} → k)) := by
  classical
  let C : unknotPart (ShiftedDottedTL.obj k t n) (0, j) →ₗ[k]
      {x : Fin n → Bool // monomialDegree t x = j} → k :=
    (LinearMap.funLeft k k Subtype.val).comp
      ((DottedTL.flat n).comp (Submodule.subtype _))
  refine ⟨LinearEquiv.ofBijective C
    ⟨(injective_iff_map_eq_zero C).2 fun F hF => ?_, fun v => ?_⟩⟩
  · have hF' : F.1 ∈ polPart (ShiftedDottedTL.obj k t n) j := by simpa [unknotPart] using F.2
    refine Subtype.ext ((DottedTL.flat_bijective n).1 (Eq.trans ?_ (map_zero _).symm))
    funext x
    by_contra hx
    exact hx (congrFun hF ⟨x, mem_polPart_obj.1 hF' x hx⟩)
  · obtain ⟨F, hF⟩ := (DottedTL.flat_bijective (k := k) n).2
      fun x => if h : monomialDegree t x = j then v ⟨x, h⟩ else 0
    have hmem : F ∈ polPart (ShiftedDottedTL.obj k t n) j := mem_polPart_obj.2 fun x hx => by
      by_contra hd
      exact hx (by rw [hF]; exact dif_neg hd)
    refine ⟨⟨F, by simpa [unknotPart] using hmem⟩, funext fun x => ?_⟩
    change DottedTL.flat n F x.1 = v x
    rw [hF]; exact dif_pos x.2

/-- **The graded dimension at `q^t cⁿ` is `q^t (q + q⁻¹)ⁿ`**, all in homological degree `0`. -/
theorem finrank_unknotFunctor {K : Type} [Field K] (t : ℤ) (n : ℕ) (p : ℤ × ℤ) :
    (Module.finrank K ((unknotFunctor (k := K)).toFunctor.obj
        (powers K (fun _ => t) (fun _ => n)) p) : ℤ) =
      if p.1 = 0 then ((T t : LaurentPolynomial ℤ) * (T 1 + T (-1)) ^ n).coeff p.2 else 0 := by
  classical
  obtain ⟨i, j⟩ := p
  rcases eq_or_ne i 0 with rfl | hi
  · obtain ⟨e⟩ := nonempty_unknotPart_equiv (k := K) t n j
    rw [if_pos rfl, show Module.finrank K ((unknotFunctor (k := K)).toFunctor.obj
      (powers K (fun _ => t) (fun _ => n)) (0, j)) = _ from e.finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, ← DottedTL.sum_T_weight,
      Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ =>
      (T_add (R := ℤ) t (2 * (Kirby.Pol.weight x : ℤ) - n)).symm,
      AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp only [T_apply, Finset.sum_boole]
    refine congrArg Nat.cast (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
    simp only [monomialDegree]
    omega
  · rw [if_neg hi]
    have : Subsingleton (unknotPart (ShiftedDottedTL.obj K t n) (i, j)) := by
      rw [unknotPart, if_neg hi]
      infer_instance
    exact Nat.cast_eq_zero.2 (Module.finrank_zero_of_subsingleton (M := unknotPart _ _))

end FoamCat.KirbyColour

end
