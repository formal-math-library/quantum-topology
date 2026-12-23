/-
Two vertices of labelled tetrahedra that come from the two sides of a face.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ThetaPairing

/-!
# Glued vertices of labelled tetrahedra

The graphs of the two tetrahedra at a face have a vertex for the face. An odd permutation of the
positions matches their edges, each seen from the other end, so it reverses the cyclic order at the
vertex. The pairing of symmetrised vectors at the two vertices does not depend on the first edge,
and with generic simple colours there are dual families spanning both symmetrised spaces.

## Main definitions

* `SpineCalculus.partnerFirstEdge`: the first edge matched with a given one.
* `SpineCalculus.vertexPairing`: the pairing read at a given first edge.

## Main results

* `SpineCalculus.vertexPairing_eq_of_apply_zero_eq`: it does not depend on the first edge.
* `SpineCalculus.exists_vertexDualFamilies`.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB TetrahedralLabelling TuraevViro

/-- An odd relabelling takes the edge opposite to a pair to the reversed opposite edge. -/
theorem oppositeEdge_of_odd : ∀ ρ : Equiv.Perm (Fin 4), Equiv.Perm.sign ρ = -1 → ∀ a b, a ≠ b →
    oppositeEdge (ρ a) (ρ b) = (ρ (oppositeEdge a b).2, ρ (oppositeEdge a b).1) := by
  decide +kernel

/-- The edge opposite to a pair avoids it and has two distinct vertices. -/
theorem oppositeEdge_ne : ∀ a b : Fin 4, a ≠ b → (oppositeEdge a b).1 ≠ a ∧
    (oppositeEdge a b).2 ≠ a ∧ (oppositeEdge a b).1 ≠ (oppositeEdge a b).2 := by
  decide

/-- The first edge on the other side of a gluing `ρ` that is matched with the first edge `τ`: the
edge to `τ 1` becomes the last one. -/
def partnerFirstEdge (ρ : Equiv.Perm (Fin 4)) (hρ : Equiv.Perm.sign ρ = -1)
    (τ : alternatingGroup (Fin 4)) : alternatingGroup (Fin 4) :=
  ⟨ρ * τ.1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by
    simp [hρ, Equiv.Perm.mem_alternatingGroup.1 τ.2])⟩

/-- A turn on one side is two turns on the other. -/
theorem partnerFirstEdge_turn (ρ : Equiv.Perm (Fin 4)) (hρ : Equiv.Perm.sign ρ = -1)
    (τ : alternatingGroup (Fin 4)) :
    partnerFirstEdge ρ hρ (τ * turn) = partnerFirstEdge ρ hρ τ * turn * turn := by
  refine Subtype.ext ?_
  simp only [partnerFirstEdge, Subgroup.coe_mul, mul_assoc]
  rw [show (turn.1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) = Equiv.swap 1 2 * (turn.1 * turn.1) by
    decide +kernel]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L L' : TetrahedralLabelling C} {ρ : Equiv.Perm (Fin 4)} {a : Fin 4}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends at the matched first edge are the ends seen from the other side in reverse order. -/
theorem ends_partnerFirstEdge (hρ : Equiv.Perm.sign ρ = -1)
    (hflip : ∀ b (h : a ≠ b), L'.edgeEnd (ρ a) (ρ b) (ρ.injective.ne h) = flipEnd (L.edgeEnd a b h))
    (τ : alternatingGroup (Fin 4)) (hτ : τ.1 0 = a) :
    L'.ends (partnerFirstEdge ρ hρ τ) =
      [flipEnd (L.edgeEnd (τ.1 0) (τ.1 2) (τ.1.injective.ne (by decide))),
        flipEnd (L.edgeEnd (τ.1 0) (τ.1 3) (τ.1.injective.ne (by decide))),
        flipEnd (L.edgeEnd (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide)))] := by
  subst hτ
  rw [← hflip (τ.1 1), ← hflip (τ.1 2), ← hflip (τ.1 3)]
  rfl

variable [PivotalCategoryB C]

/-- Turning commutes with a renaming of the ends. -/
theorem turnEnds_eqToHom {a b c a' b' c' : C × Bool} (ha : a = a') (hb : b = b') (hc : c = c')
    (z : 𝟙_ C ⟶ rowObj (endRow id [a, b, c])) :
    turnEnds (z ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
        (show [a, b, c] = [a', b', c'] by rw [ha, hb, hc]))) =
      turnEnds z ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
        (show [b, c, a] = [b', c', a'] by rw [ha, hb, hc])) := by
  subst ha hb hc
  simp

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {I₀ : ObjectProperty C} {d : C → k}

/-- The pairing of vectors at two glued vertices, read at the first edge `τ` of the first. -/
noncomputable def vertexPairing (I₀ : ObjectProperty C) (d : C → k)
    (hρ : Equiv.Perm.sign ρ = -1)
    (hflip : ∀ b (h : a ≠ b), L'.edgeEnd (ρ a) (ρ b) (ρ.injective.ne h) = flipEnd (L.edgeEnd a b h))
    (x : ∀ τ, L.multiplicitySpace τ) (y : ∀ τ, L'.multiplicitySpace τ)
    (τ : alternatingGroup (Fin 4)) (hτ : τ.1 0 = a) : k :=
  thetaPairing k I₀ d (x τ) (y (partnerFirstEdge ρ hρ τ) ≫ eqToHom
    (congrArg (fun l => rowObj (endRow id l)) (ends_partnerFirstEdge hρ hflip τ hτ)))

variable (hρ : Equiv.Perm.sign ρ = -1)
  (hflip : ∀ b (h : a ≠ b), L'.edgeEnd (ρ a) (ρ b) (ρ.injective.ne h) = flipEnd (L.edgeEnd a b h))

/-- A turn at the first vertex does not change the pairing. -/
theorem vertexPairing_turn (h : FurtherTheory.IsTrivalentAmbidextrous k I₀ d)
    (hI : ∀ b (hb : a ≠ b), I₀ (L.edgeEnd a b hb).1) {x : ∀ τ, L.multiplicitySpace τ}
    {y : ∀ τ, L'.multiplicitySpace τ} (hx : L.IsSymmetrized x) (hy : L'.IsSymmetrized y)
    (τ : alternatingGroup (Fin 4)) (hτ : τ.1 0 = a) (hτ' : (τ * turn).1 0 = a) :
    vertexPairing I₀ d hρ hflip x y (τ * turn) hτ' = vertexPairing I₀ d hρ hflip x y τ hτ := by
  subst hτ
  have hne : ∀ i : Fin 4, 0 ≠ i → τ.1 0 ≠ τ.1 i := fun i hi => τ.1.injective.ne hi
  have hy2 : y (partnerFirstEdge ρ hρ (τ * turn)) =
      L'.cyclicMap _ (L'.cyclicMap _ (y (partnerFirstEdge ρ hρ τ))) ≫ eqToHom
        (congrArg (fun σ => rowObj (endRow id (L'.ends σ)))
          (partnerFirstEdge_turn ρ hρ τ).symm) := by
    rw [L'.vector_congr (partnerFirstEdge_turn ρ hρ τ) y, hy, hy]
  unfold vertexPairing
  rw [hx τ, hy2]
  refine Eq.trans ?_ (thetaPairing_turnEnds h (hI _ (hne 1 (by decide))) (hI _ (hne 3 (by decide)))
    (hI _ (hne 2 (by decide))) (x τ) _)
  refine congrArg (thetaPairing k I₀ d (turnEnds (x τ))) ?_
  erw [turnEnds_eqToHom ?_ ?_ ?_, turnEnds_eqToHom ?_ ?_ ?_]
  · simp only [Category.assoc, eqToHom_trans]
    rfl
  all_goals exact hflip _ _

/-- The pairing of symmetrised vectors does not depend on the first edge. -/
theorem vertexPairing_eq_of_apply_zero_eq (h : FurtherTheory.IsTrivalentAmbidextrous k I₀ d)
    (hI : ∀ b (hb : a ≠ b), I₀ (L.edgeEnd a b hb).1) {x : ∀ τ, L.multiplicitySpace τ}
    {y : ∀ τ, L'.multiplicitySpace τ} (hx : L.IsSymmetrized x) (hy : L'.IsSymmetrized y)
    (τ σ : alternatingGroup (Fin 4)) (hτ : τ.1 0 = a) (hσ : σ.1 0 = a) :
    vertexPairing I₀ d hρ hflip x y σ hσ = vertexPairing I₀ d hρ hflip x y τ hτ := by
  obtain rfl | rfl | rfl := eq_turn_or τ σ (hσ.trans hτ.symm)
  · rfl
  · exact vertexPairing_turn hρ hflip h hI hx hy τ hτ hσ
  · exact (vertexPairing_turn hρ hflip h hI hx hy _ ((turn_mul_apply_zero τ).trans hτ) hσ).trans
      (vertexPairing_turn hρ hflip h hI hx hy τ hτ _)

section Families

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Category.{v} C] [MonoidalCategory C] [Preadditive C] in
/-- A choice of one first edge at every vertex, a given one at its vertex. -/
theorem exists_firstEdges (τ : alternatingGroup (Fin 4)) :
    ∃ t : Fin 4 → alternatingGroup (Fin 4), (∀ v, (t v).1 0 = v) ∧ t (τ.1 0) = τ := by
  refine ⟨Function.update frame (τ.1 0) τ, fun v => ?_, Function.update_self ..⟩
  rcases eq_or_ne v (τ.1 0) with rfl | h
  · rw [Function.update_self]
  · rw [Function.update_of_ne h]
    fin_cases v <;> rfl

variable (k) in
include k in
/-- Every vector at a first edge belongs to a symmetrised family. -/
theorem exists_symmetrized (L : TetrahedralLabelling C) (τ : alternatingGroup (Fin 4))
    (φ : L.multiplicitySpace τ) : ∃ x, L.IsSymmetrized x ∧ x τ = φ := by
  obtain ⟨t, ht, hτ⟩ := exists_firstEdges τ
  obtain ⟨⟨x, hx⟩, h⟩ := (L.bijective_symmetrized (k := k) t ht).2
    (Function.update (fun v => (0 : L.multiplicitySpace (t v))) (τ.1 0)
      (L.transportLinearMap (k := k) hτ.symm φ))
  refine ⟨x, hx, ?_⟩
  have h' := congrFun h (τ.1 0)
  simp only [Function.update_self] at h'
  rw [L.vector_congr hτ.symm x, h']
  simp [transportLinearMap]

/-- An expansion of a symmetrised family at one first edge holds at all first edges of the
vertex. -/
theorem eq_sum_of_eq_sum (L : TetrahedralLabelling C) {ι : Type*} [Fintype ι] (c : ι → k)
    {z : ∀ τ, L.multiplicitySpace τ} {x : ι → ∀ τ, L.multiplicitySpace τ} (hz : L.IsSymmetrized z)
    (hx : ∀ i, L.IsSymmetrized (x i)) {τ : alternatingGroup (Fin 4)}
    (h : z τ = ∑ i, c i • x i τ) (σ : alternatingGroup (Fin 4)) (hσ : σ.1 0 = τ.1 0) :
    z σ = ∑ i, c i • x i σ := by
  rw [hz.eq_carry (k := k) τ σ hσ, h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← (hx i).eq_carry τ σ hσ]

variable {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}

include hflip in
/-- With generic simple colours two glued vertices have dual families that span their symmetrised
spaces. -/
theorem exists_vertexDualFamilies (hC : RelativeModular.IsAmbidextrousSpherical k 𝒞 X d)
    (hI : ∀ b (hb : a ≠ b), RelativeModular.IsGenericSimple k 𝒞 X (L.edgeEnd a b hb).1) :
    ∃ (n : ℕ) (x : Fin n → ∀ τ, L.multiplicitySpace τ) (y : Fin n → ∀ τ, L'.multiplicitySpace τ),
      (∀ i, L.IsSymmetrized (x i)) ∧ (∀ i, L'.IsSymmetrized (y i)) ∧
      (∀ z, L.IsSymmetrized z → ∃ c : Fin n → k, ∀ τ, τ.1 0 = a → z τ = ∑ i, c i • x i τ) ∧
      (∀ z, L'.IsSymmetrized z → ∃ c : Fin n → k, ∀ τ, τ.1 0 = ρ a → z τ = ∑ i, c i • y i τ) ∧
      ∀ i j τ (hτ : τ.1 0 = a),
        vertexPairing (RelativeModular.IsGenericSimple k 𝒞 X) d hρ hflip (x i) (y j) τ hτ =
          if i = j then 1 else 0 := by
  classical
  have h0 : (frame a).1 0 = a := by fin_cases a <;> rfl
  set τ := frame a
  clear_value τ
  subst h0
  set τ' := partnerFirstEdge ρ hρ τ
  have hcast := congrArg (fun l => rowObj (endRow id l)) (ends_partnerFirstEdge hρ hflip τ rfl)
  obtain ⟨n, u, v, hu, hv, huv⟩ := exists_thetaBases hC
    (hI _ (τ.1.injective.ne (show (0 : Fin 4) ≠ 1 by decide)))
    (hI _ (τ.1.injective.ne (show (0 : Fin 4) ≠ 3 by decide)))
    (hI _ (τ.1.injective.ne (show (0 : Fin 4) ≠ 2 by decide)))
  choose x hx hxu using fun i => exists_symmetrized k L τ (u i)
  choose y hy hyv using fun i => exists_symmetrized k L' τ' (v i ≫ eqToHom hcast.symm)
  refine ⟨n, x, y, hx, hy, fun z hz => ?_, fun z hz => ?_, fun i j σ hσ => ?_⟩
  · obtain ⟨c, hc⟩ := hu (z τ)
    exact ⟨c, fun σ hσ => eq_sum_of_eq_sum L c hz hx (hc.trans
      (Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (hxu i).symm)) σ hσ⟩
  · obtain ⟨c, hc⟩ := hv (z τ' ≫ eqToHom hcast)
    refine ⟨c, fun σ hσ => eq_sum_of_eq_sum L' c hz hy (τ := τ') ?_ σ ?_⟩
    · have := congrArg (· ≫ eqToHom hcast.symm) hc
      simpa [hyv, Preadditive.sum_comp, Linear.smul_comp] using this
    · exact hσ.trans (congrArg ρ rfl)
  · rw [vertexPairing_eq_of_apply_zero_eq hρ hflip hC.isTrivalentAmbidextrous hI (hx i) (hy j) τ σ
      rfl hσ]
    unfold vertexPairing
    rw [hxu]
    refine (congrArg (thetaPairing k _ d (u i)) ?_).trans (huv i j)
    rw [show y j (partnerFirstEdge ρ hρ τ) = _ from hyv j]
    simp

end Families

end SpineCalculus
