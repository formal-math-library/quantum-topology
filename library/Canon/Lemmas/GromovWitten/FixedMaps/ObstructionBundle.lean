/-
The bundle of the obstructions of pulled back line bundles of negative degree.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyNodes
import Canon.Lemmas.GromovWitten.FixedMaps.PoleEuler
import Canon.Lemmas.GromovWitten.FixedMaps.VertexEnds

/-!
# Obstructions of pulled back line bundles

Let `f` be a fixed stable map from a curve `C` to the sphere with a given numbered graph.  By Serre
duality `H¹(C, f^*O(l))` is dual to the differentials on `C` with values in `f^*O(-l)`.  For `l < 0`
such a differential is given by its restrictions to the curves at the vertices, which may have
simple poles at the covers, by its residues at the nodes between two covers and by inner
coefficients on the covers.

## Main definitions

* `GromovWitten.FixedMaps.obstructionBundle`: the bundle of the spaces `H¹(C, f^*O(l))`.

## Main results

* `GromovWitten.FixedMaps.eulerClass_obstructionBundle`: its Euler class.
-/

open Finset FurtherTheory FurtherNotions GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

/-- The **bundle of the spaces `H¹(C, f^*O(l))`**, if `l` is negative or the maps are constant: the
dual of the differentials with poles at the covers on every curve at a vertex, the residues at the
nodes between two covers, and the classes of `z ^ (-r)` on a cover of degree `d`, for
`0 < r < -l d`.  Here `t` is the weight of the torus on the tangent line at `0` and `w` that on the
fibre of `O(l)` there. -/
def obstructionBundle (t w : ℂ) (l : ℤ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  (TorusBundle.pi fun v : CurveVertex Γ m => .single v.1 (poleBundle _ (endMarks Γ m v _)).dual
      (frameWeight t w l v.1.isRight)).sum
    ((TorusBundle.pi fun v : DoublePoint Γ m => .line v.1 (frameWeight t w l v.1.isRight)).sum
      (.pi fun k => .pi fun r : Ioo (0 : ℤ) (-l * Γ.degree k) =>
        .line (.inl (Γ.ends k).1) (w + (r : ℤ) * (t / (Γ.degree k : ℕ)))))

theorem getElem?_place (y : Fin e × Bool ⊕ Fin (h + n)) :
    (slots Γ m (slotVertex Γ m y))[place Γ m y]? = some y :=
  (exists_getElem?_slots (Γ := Γ) (m := m) y).choose_spec.2

/-- The covers at a curve end at different marked points. -/
theorem card_endMarks {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) :
    (endMarks Γ m v (numPoints Γ m v)).card = (coverEnds Γ m v).card := by
  have hs {s : Fin e × Bool} (h : s ∈ coverEnds Γ m v) : slotVertex Γ m (.inl s) = v :=
    (mem_filter.1 h).2
  refine (card_bij (fun s h => ⟨place Γ m (.inl s), by
    have h1 := hs h
    subst h1
    exact place_lt Γ m hv⟩) (fun s h => ?_) (fun s h s' h' heq => ?_) fun y hy => ?_).symm
  · have h1 := hs h
    subst h1
    exact mem_endMarks.2 ⟨s, getElem?_place Γ m (.inl s)⟩
  · have h1 := getElem?_place Γ m (.inl s)
    have h2 := getElem?_place Γ m (.inl s')
    rw [hs h] at h1
    rw [hs h', ← show place Γ m (.inl s) = place Γ m (.inl s') from congrArg Fin.val heq] at h2
    exact Sum.inl_injective (Option.some_injective _ (h1.symm.trans h2))
  · obtain ⟨s, hy⟩ := mem_endMarks.1 hy
    exact ⟨s, mem_filter.2 ⟨mem_univ _, slotVertex_of_getElem? hy⟩, Fin.ext (place_eq Γ m hy)⟩

/-- A product over the elements with a property. -/
theorem prod_coe_eq {ι M : Type*} [Fintype ι] [CommMonoid M] (p : ι → Prop) [DecidablePred p]
    [Fintype {i // p i}] (f : ι → M) : ∏ i : {i // p i}, f i = ∏ i, if p i then f i else 1 := by
  rw [← prod_filter]
  exact (prod_subtype _ (by simp) f).symm

open Classical in
/-- The **Euler class** of the spaces `H¹(C, f^*O(l))`. -/
theorem eulerClass_obstructionBundle (t w : ℂ) (l : ℤ) :
    (obstructionBundle Γ m t w l).eulerClass (two_lt_numPoints Γ m) =
      (∏ v : Fin a ⊕ Fin b, if IsPoint Γ m v then algebraMap ℂ _ (if (coverEnds Γ m v).card = 2 then
          frameWeight t w l v.isRight else 1)
        else algebraMap ℂ _ (frameWeight t w l v.isRight ^ ((coverEnds Γ m v).card - 1)) *
          atVertex Γ m v (dualHodgeClass _ _ (frameWeight t w l v.isRight))) *
      ∏ k, algebraMap ℂ _ (∏ r ∈ Ioo (0 : ℤ) (-l * Γ.degree k),
        (w + r * (t / (Γ.degree k : ℕ)))) := by
  have h2 (v : CurveVertex Γ m) : (TorusBundle.single v.1 (poleBundle _ (endMarks Γ m v _)).dual
      (frameWeight t w l v.1.isRight)).eulerClass (two_lt_numPoints Γ m) =
      algebraMap ℂ _ (frameWeight t w l v.1.isRight ^ ((coverEnds Γ m v.1).card - 1)) *
        atVertex Γ m v.1 (dualHodgeClass _ _ (frameWeight t w l v.1.isRight)) := by
    rw [TorusBundle.eulerClass_single, eulerAt_dual_poleBundle, card_endMarks Γ m v.2, map_mul,
      AlgHom.commutes]
  rw [obstructionBundle, TorusBundle.eulerClass_sum, TorusBundle.eulerClass_sum]
  simp only [TorusBundle.eulerClass_pi, TorusBundle.eulerClass_line, h2]
  rw [prod_coe_eq (fun v => ¬ IsPoint Γ m v) fun v => algebraMap ℂ _ (frameWeight t w l
      v.isRight ^ ((coverEnds Γ m v).card - 1)) * atVertex Γ m v (dualHodgeClass _ _
        (frameWeight t w l v.isRight)),
    prod_coe_eq (fun v => IsPoint Γ m v ∧ (coverEnds Γ m v).card = 2) fun v =>
      algebraMap ℂ _ (frameWeight t w l v.isRight), ← mul_assoc, ← prod_mul_distrib]
  congr 1
  · refine prod_congr rfl fun v _ => ?_
    by_cases hv : IsPoint Γ m v
    · simp only [hv, not_true, if_false, one_mul, true_and, if_true]
      split_ifs
      exacts [rfl, (map_one _).symm]
    · simp only [hv, not_false_iff, if_true, false_and, if_false, mul_one]
  · refine prod_congr rfl fun k _ => ?_
    rw [← map_prod]
    exact congrArg _ (prod_coe_sort (Ioo (0 : ℤ) (-l * Γ.degree k)) fun r : ℤ =>
      w + r * (t / (Γ.degree k : ℕ)))

open Classical in
/-- The Euler class of the spaces `H¹(C, f^*O(2))`. -/
theorem eulerClass_tangentObstruction (t : ℂ) :
    (tangentObstruction Γ m t).eulerClass (two_lt_numPoints Γ m) =
      ∏ v : Fin a ⊕ Fin b, if IsPoint Γ m v then 1 else
        atVertex Γ m v (dualHodgeClass _ _ (frameWeight t t 2 v.isRight)) := by
  rw [tangentObstruction, TorusBundle.eulerClass_pi]
  simp only [TorusBundle.eulerClass_single, eulerAt_dual_hodgeBundle]
  rw [prod_coe_eq (fun v => ¬ IsPoint Γ m v) fun v => atVertex Γ m v (dualHodgeClass _ _
    (frameWeight t t 2 v.isRight))]
  exact prod_congr rfl fun v _ => ite_not ..

end GromovWitten.FixedMaps
