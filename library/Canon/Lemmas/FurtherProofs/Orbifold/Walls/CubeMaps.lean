/-
The exact complex of a cube from sweeps between its links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageMap
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.TripleStep
import Canon.Lemmas.FurtherProofs.SingularCube.Anticommute
import Canon.Lemmas.FurtherProofs.SingularCube.FaceHomology

/-!
# The exact complex of a cube

The links of a cube lie along walls of one four-orbifold.  For three successive changes in one ball
let there be a sweep whose numbers of solutions are an isomorphism on homology.  Then there is a
complex of the cube which is exact along its lines, and its maps along the edges are those of the
parts between the walls.  Some of the families between the links may be given.

## Main result

* `FurtherProofs.Orbifold.CubeParts.IsSystem.exists_complex`: **the exact complex of a cube**.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Filter Function
open FurtherProofs.InstantonKnot (Slab)
open SingularInstanton (inducedHom IsChainHom)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism SingularCube GaugeAnalysis

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ}

/-- Signs do not matter. -/
private theorem isHomologyIso_sign {G G' : Type*} [Fintype G] [Finite G']
    {d : (G →₀ ℤ) →+ (G →₀ ℤ)} {d' : (G' →₀ ℤ) →+ (G' →₀ ℤ)} {A : G → G' → ℤ}
    (h : IsHomologyIso d d' (ofMatrix A)) (s : ℤˣ) :
    IsHomologyIso d d' (ofMatrix fun x y => s * A x y) := by
  have h1 := h.sign_smul 1 1 s
  rw [Units.val_one, one_smul, one_smul] at h1
  convert h1 using 1
  ext x y
  simp [ofMatrix_apply, Finset.mul_sum, mul_left_comm]

/-- The change along an edge. -/
private theorem changes_embed_raise {u : Fin n → Fin 2} {i : Fin n} (hi : u i = 0) :
    changes (embed (raise n (update u i 1))) (embed (raise n u)) = {(i, 0)} := by
  have h1 (v : Fin n → Fin 2) (k) : (embed (raise n v) k : ℕ) = v k := rfl
  ext ⟨k, j⟩
  rw [mem_changes, Finset.mem_singleton, Prod.mk.injEq, h1, h1]
  rcases eq_or_ne k i with rfl | hk
  · rw [hi, update_self]
    show 0 ≤ (j : ℕ) ∧ (j : ℕ) < 1 ↔ k = k ∧ j = 0
    simp
  · rw [update_of_ne hk]
    exact iff_of_false (fun h => h.1.not_gt h.2) fun h => hk h.1

variable {S : (Fin n → Fin 6) → FloerSlice} {K : ∀ v, Wall F (S v).datum r}

/-- **The edges** of a complex with the numbers of solutions on the parts between the walls. -/
private theorem isMap_edge (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hr : 0 ≤ r)
    {f : ∀ v u : Fin n → Fin 3, (S (embed v)).Chain →+ (S (embed u)).Chain}
    (hf : ∀ v, f v v = (-1 : ℤ) ^ (∑ i, (v i : ℕ)) • (S (embed v)).boundary)
    (hf0 : ∀ v u, ¬u ≤ v → f v u = 0)
    (hf1 : ∀ i : Fin n, IsComplexOn f (corner n i ∪ corner n (i + 1))) {u : Fin n → Fin 2}
    {i : Fin n} (hi : u i = 0)
    {p : Passage (K (embed (raise n (update u i 1)))) (K (embed (raise n u)))}
    {P : Family p.bundle (Times (changes (embed (raise n (update u i 1))) (embed (raise n u))))}
    (hP : p.IsComplete P c) {s : ℤˣ}
    (hs : f (raise n (update u i 1)) (raise n u) = (s : ℤ) • ofMatrix (p.number hP))
    {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    {B : Bordism (fun _ : Unit => S (embed (raise n (update u i 1))))
      fun _ : Unit => S (embed (raise n u))} {a R}
    (hB : B.IsPart F {x | 0 < (K (embed (raise n (update u i 1)))).place x ∧
      (K (embed (raise n u))).place x < 0} (fun _ q => (K _).map (δ * (1 - q.1)⁻¹, q.2))
      (fun _ q => (K _).map (-(δ' * (1 + q.1)⁻¹), q.2)) (fun _ _ => .refl ℝ ℍ[ℝ])
      (fun _ _ => .refl ℝ ℍ[ℝ]) a R) :
    B.IsMap (inducedHom _ _ (f (raise n (update u i 1)) (raise n u))) := by
  have := subsingleton_times (changes_embed_raise hi)
  have hss : (s : ℤ) * s = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  let k : Fin n := ⟨n - 1, Nat.sub_lt i.pos one_pos⟩
  have hk : (k : ℕ) + 1 = n := Nat.sub_add_cancel i.pos
  have h2 : IsChainHom (S (embed (raise n (update u i 1)))).boundary
      (S (embed (raise n u))).boundary (f (raise n (update u i 1)) (raise n u)) :=
    isChainHom_edge (D := fun v => (S (embed (raise n v))).boundary)
      (f := fun v w => f (raise n v) (raise n w)) (fun v => hf (raise n v))
      (fun v w h => hf0 _ _ fun h' => h fun k => h' k)
      (isComplexOn_raise hf0 (by rw [hk]; exact Finset.subset_union_right) (hf1 k)) hi
  have h3 : ofMatrix (p.number hP) = (s : ℤ) • f (raise n (update u i 1)) (raise n u) := by
    rw [hs, smul_smul, hss, one_smul]
  have h4 : inducedHom _ _ (f (raise n (update u i 1)) (raise n u)) =
      (s : ℤ) • FloerSlice.homologyMap (p.number hP) := AddMonoidHom.ext fun x => by
    show _ = (s : ℤ) • inducedHom _ _ (ofMatrix (p.number hP)) x
    rw [h3, inducedHom_smul h2, smul_smul, hss, one_smul]
  exact h4 ▸ (p.isMap_number hr hM hδ hδ' hB hP).smul s

namespace CubeParts

variable {H : Fin n × Fin 4 → FloerSlice} {J : ∀ z, Wall F (H z).datum r} {X : CubeParts K J}
  {V : ∀ z, Family (X.inside z).bundle Unit} {L : Slab r}

/-- Signs of the necks of a system.  They are given, or they are any signs. -/
private theorem exists_isSign {B : Set (Fin n → Fin 6)}
    {σ : (Fin n → Fin 2) → (Fin n → Fin 2) → ℤˣ}
    (hσ : ∀ ⦃v w u : Fin n → Fin 2⦄ (h : embed (raise n u) < embed (raise n w))
      (h' : embed (raise n w) < embed (raise n v)), embed (raise n v) ∈ B → ∃ χ : ℤˣ,
        (X.neck h h').IsSign L (fun _ => χ) ∧ (σ v w * σ w u * σ v u : ℤ) =
          (-1) ^ (∑ i, (u i : ℕ)) * InstantonKnot.productSign Unit ℝ * χ *
            (isCut_changes h h').sign)
    ⦃v w u : Fin n → Fin 6⦄ (h : u < w) (h' : w < v) : ∃ χ, (X.neck h h').IsSign L χ ∧
      ∀ v' w' u' : Fin n → Fin 2, v = embed (raise n v') → w = embed (raise n w') →
        u = embed (raise n u') → v ∈ B → ∀ t, (σ v' w' * σ w' u' * σ v' u' : ℤ) =
          (-1) ^ (∑ i, (u' i : ℕ)) * InstantonKnot.productSign Unit ℝ * χ t *
            (isCut_changes h h').sign := by
  have he {v v' : Fin n → Fin 2} (h : embed (raise n v) = embed (raise n v')) : v = v' :=
    funext fun k => Fin.ext (congrArg (fun w => (w k : ℕ)) h)
  by_cases h1 : ∃ v' w' u' : Fin n → Fin 2, v = embed (raise n v') ∧ w = embed (raise n w') ∧
      u = embed (raise n u') ∧ v ∈ B
  · obtain ⟨v', w', u', rfl, rfl, rfl, hv⟩ := h1
    obtain ⟨χ, hχ, h2⟩ := hσ h h' hv
    refine ⟨fun _ => χ, hχ, fun v w u hv hw hu _ _ => ?_⟩
    rw [← he hv, ← he hw, ← he hu, h2]
  · obtain ⟨χ, hχ⟩ := (X.neck h h').exists_isSign L
    exact ⟨χ, hχ, fun v' w' u' hv hw hu hB => (h1 ⟨v', w', u', hv, hw, hu, hB⟩).elim⟩

/-- **The exact complex of a cube** exists if three successive changes in one ball have a sweep
whose numbers of solutions are an isomorphism on homology.  The last clause but one describes the
maps along the edges: they are those of the parts which are cut out along the walls.  Between the
links of a system the families are given, and the maps are their numbers of solutions.  The signs of
the necks determine the signs `σ` of these maps, up to signs `η` of the links. -/
theorem IsSystem.exists_complex [Nonempty (S 0).Generator] {b : ℝ} {B : Set (Fin n → Fin 6)}
    {G : ∀ ⦃v u⦄ (h : u < v), Family (X.passage h).bundle (Times (changes v u))}
    (hG : X.IsSystem L b B G) (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hb : 0 ≤ b)
    (hc : b + 14 * ((n : ℝ) + 1) ≤ c) (hL : c + 7 ≤ L.lower) (hr : L.upper + 2 ≤ r)
    (hV : ∀ z, (X.inside z).IsComplete (V z) 7)
    (hV' : ∀ z, (V z).HasDimensionsAlong (X.inside z).ends ⊤ 1)
    (hR : ∀ ⦃z z' v w w' u⦄ (h : IsTriple z z' v w w' u), ∃ (R : Family (X.passage h.lt).bundle ℝ)
      (hR : WallPart.IsSweep (X.pairNeck h.happenBetween_first) (X.pairNeck h.happenBetween_last) L
        (V z) (V z') R c), IsHomologyIso (S v).boundary (S u).boundary (ofMatrix fun x y =>
          (X.passage h.lt).signs.number hR.isAlmostComplete.isIn.toIsOver univ
            (limits (fun _ => x) fun _ => y))) {σ : (Fin n → Fin 2) → (Fin n → Fin 2) → ℤˣ}
    (hσ : ∀ ⦃v w u : Fin n → Fin 2⦄ (h : embed (raise n u) < embed (raise n w))
      (h' : embed (raise n w) < embed (raise n v)), embed (raise n v) ∈ B → ∃ χ : ℤˣ,
        (X.neck h h').IsSign L (fun _ => χ) ∧ (σ v w * σ w u * σ v u : ℤ) =
          (-1) ^ (∑ i, (u i : ℕ)) * InstantonKnot.productSign Unit ℝ * χ *
            (isCut_changes h h').sign) :
    ∃ (f : ∀ v u : Fin n → Fin 3, (S (embed v)).Chain →+ (S (embed u)).Chain)
      (η : (Fin n → Fin 2) → ℤˣ),
      (∀ v, f v v = (-1 : ℤ) ^ (∑ i, (v i : ℕ)) • (S (embed v)).boundary) ∧
      (∀ v u, ¬u ≤ v → f v u = 0) ∧
      (∀ i : Fin n, IsComplexOn f (corner n i ∪ corner n (i + 1))) ∧
      (∀ i : Fin n, ∀ v ∈ corner n i, IsExactOn f (line i v)) ∧
      (∀ (u : Fin n → Fin 2) (i : Fin n), u i = 0 →
        ∀ {δ δ' : ℝ}, 0 < δ → 0 < δ' →
          ∀ {W : Bordism (fun _ : Unit => S (embed (raise n (update u i 1))))
            fun _ : Unit => S (embed (raise n u))} {a R}, W.IsPart F
              {x | 0 < (K (embed (raise n (update u i 1)))).place x ∧
                (K (embed (raise n u))).place x < 0} (fun _ q => (K _).map (δ * (1 - q.1)⁻¹, q.2))
              (fun _ q => (K _).map (-(δ' * (1 + q.1)⁻¹), q.2)) (fun _ _ => .refl ℝ ℍ[ℝ])
              (fun _ _ => .refl ℝ ℍ[ℝ]) a R →
                W.IsMap (inducedHom _ _ (f (raise n (update u i 1)) (raise n u)))) ∧
      ∀ ⦃v u : Fin n → Fin 2⦄ (h : embed (raise n u) < embed (raise n v))
        (hv : embed (raise n v) ∈ B), f (raise n v) (raise n u) =
          (η v * η u * σ v u : ℤ) • ofMatrix ((X.passage h).number (hG.isComplete h hv)) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h0 := L.nonneg
  have h1 := L.lt
  obtain ⟨P, Q, hPG, hP⟩ := hG.exists_families hM hb hc (by linarith) (by linarith) (by linarith) hV
    hV'
  choose χ hχ hχσ using X.exists_isSign hσ
  obtain ⟨t, f, s, hf, hf0, hfP, hs, hf1, hf2⟩ := (eventually_exists_isExactOn (p := X.passage)
    (k := X.neck) (P := P) hM (by linarith) (by linarith) (by linarith) hr hχ
    (fun i v hv u hu h hi => ⟨(hP h ⟨i, hv, hu, hi⟩).1, (hP h ⟨i, hv, hu, hi⟩).2.1⟩)
    fun i v hv u hu h hi hj => by
      obtain ⟨z, z', w, w', ht⟩ := exists_isTriple hv hu hi hj
      obtain ⟨R, hR', hRi⟩ := hR ht
      obtain ⟨s, hs⟩ := exists_hasTripleStep hM (by linarith) (by linarith) (by linarith)
        (by linarith) (fun z => (hV z).mono (by linarith)) hV' hP ht hR'
      exact ⟨_, hs, isHomologyIso_sign hRi s⟩).exists
  refine ⟨f, fun v => if v = 0 then 1 else s (raise n v) (raise n 0) * σ v 0, hf, hf0, hf1, hf2,
    fun u i hi δ δ' hδ hδ' W a R hW => ?_, fun v u h hv => ?_⟩
  · have h2 : u < update u i 1 := lt_update_self_iff.2 (by rw [hi]; exact one_pos)
    have h3 : raise n u < raise n (update u i 1) := ⟨fun k => h2.1 k, fun h => h2.2 fun k => h k⟩
    have h4 : embed (raise n u) < embed (raise n (update u i 1)) :=
      ⟨fun k => h2.1 k, fun h => h2.2 fun k => h k⟩
    let k : Fin n := ⟨n - 1, Nat.sub_lt i.pos one_pos⟩
    have hk : (k : ℕ) + 1 = n := Nat.sub_add_cancel i.pos
    have h5 (v) : embed (raise n v) ∈ tower 5 k := embed_mem_tower <| Finset.mem_union_right _ <| by
      rw [hk, corner_self]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
    have h6 := (hP h4 ⟨k, h5 _, h5 _, (update u i 1 k).is_le.trans (by omega)⟩).1
    exact isMap_edge hM (by linarith) hf hf0 hf1 hi h6 (hfP _ _ h3 h4 h6) hδ hδ' hW
  · have h2 : f (raise n v) (raise n u) = (s (raise n v) (raise n u) : ℤ) •
        ofMatrix ((X.passage h).number (hG.isComplete h hv)) := by
      have h3 : (X.passage h).IsComplete (P h) c := by
        rw [hPG h hv]
        exact (hG.isComplete h hv).mono (by linarith)
      rw [hfP _ _ ⟨fun k => h.1 k, fun h' => h.2 fun k => h' k⟩ h h3]
      congr 2
      revert h3
      rw [hPG h hv]
      exact fun _ => rfl
    rw [h2]
    rcases isEmpty_or_nonempty (S (embed (raise n v))).Generator with hv' | hv'
    · exact AddMonoidHom.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
    rcases isEmpty_or_nonempty (S (embed (raise n u))).Generator with hu' | hu'
    · exact AddMonoidHom.ext fun x => Subsingleton.elim _ _
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact h.not_ge fun k => Nat.zero_le _
    beta_reduce
    rw [if_neg hv0, ← Units.val_mul, ← Units.val_mul]
    congr 2
    by_cases hu0 : u = 0
    · rw [hu0, if_pos rfl, mul_one, mul_assoc, Int.units_mul_self, mul_one]
    · have h3 : embed (raise n 0) < embed (raise n u) := lt_of_le_of_ne (fun k => Nat.zero_le _)
        fun h' => hu0 (funext fun k => Fin.ext (congrArg (fun w => (w k : ℕ)) h').symm)
      have h4 := (hs h3 h hv' hu' ‹Nonempty (S 0).Generator›).trans
        (hχσ h3 h v u 0 rfl rfl rfl hv t).symm
      have h5 : ∀ a b c a' b' c' : ℤˣ, (a * b * c : ℤ) = a' * b' * c' →
        a = c * c' * (b * b') * a' := by decide
      rw [if_neg hu0]
      exact h5 _ _ _ _ _ _ h4

end CubeParts

end FurtherProofs.Orbifold
