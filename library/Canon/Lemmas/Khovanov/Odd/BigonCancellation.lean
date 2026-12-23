/-
The second Reidemeister move for the odd cube: the cancellation at a bigon.
-/
import Canon.Lemmas.Khovanov.Odd.CircleCube
import Canon.Lemmas.Khovanov.BigonCube

/-!
# A bigon in the odd cube

Let a cube of circles have a bigon at the crossings `a`, `b` with small circle `W`, present when
`a` is resolved by `1` and `b` by `0`.  The pairs of states along `b` cancel the part of the
small-circle layer in which this circle is labelled by the unit against the layer where both are
resolved by `1`; the pairs along `a` cancel the layer where both are resolved by `0` against the
rest of the small-circle layer.  What is left is the face with `a` resolved by `0` and `b` by `1`,
with the submodules and the signed edge maps of the large cube.

## Main definitions and results

* `KhovanovOdd.ModCube.restrictFace`: the cube on a face, with the edges of the large cube.
* `KhovanovOdd.nonempty_homologyEquiv_bigon`: the homology of the large cube in degree `i + 1` is
  that of the face in degree `i`.
-/

namespace KhovanovOdd

open ExteriorAlgebra KhovanovB Function

section Face

variable {R M ι ι' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]
  [DecidableEq ι'] (C : ModCube R M ι')

/-- The cube on the face `ext`, its coordinate `c` being the coordinate `f c` of the large cube:
the submodules and the edge maps are those of the large cube. -/
def ModCube.restrictFace (f : ι → ι') (hf : Injective f) (ext : (ι → Bool) → ι' → Bool)
    (ext_apply : ∀ w c, ext w (f c) = w c)
    (ext_update : ∀ w c v, ext (update w c v) = update (ext w) (f c) v) : ModCube R M ι where
  obj w := C.obj (ext w)
  edge w c := C.edge (ext w) (f c)
  edge_mem w c hc x hx := by
    rw [ext_update]
    exact C.edge_mem _ _ (by rw [ext_apply]; exact hc) x hx
  anticomm w a b hab ha hb x hx := by
    simp only [ext_update]
    exact C.anticomm _ _ _ (fun h => hab (hf h)) (by rw [ext_apply]; exact ha)
      (by rw [ext_apply]; exact hb) x hx

end Face

variable {R : Type*} [CommRing R] {X : Type*} [Fintype X] [DecidableEq X]
  {ι ι' : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
  {Circ : (ι' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]
  {circ : ∀ s, X → Circ s} {p q : ι' → X} {ε : (ι' → Bool) → ι' → ℤˣ} {a b : ι'} {W : Set X}
  {A B : X}

/-- The levels of the two cancellations at a bigon: `keep` is the level of the layer that is
kept. -/
def bigonLevel (a b : ι') (keep : Fin 3) (v : ι' → Bool) : Fin 3 :=
  if v a = true then (if v b = true then 2 else 1) else (if v b = true then keep else 0)

omit [Fintype X] [DecidableEq X] [Fintype ι'] [∀ s, DecidableEq (Circ s)]
  [∀ s, Fintype (Circ s)] in
/-- In a state of the layer with the small circle the circle of a point of `W` consists of the
points of `W`. -/
theorem bigon_small_iff (hB : ReidemeisterII.IsBigon circ p q a b W A B) {v : ι' → Bool}
    (ha : v a = true) (hb : v b = false) {w : X} (hw : w ∈ W) (x : X) :
    circ v x = circ v w ↔ x ∈ W :=
  eq_comm.trans (hB.small v ha hb w hw x)

omit [Fintype X] [DecidableEq X] [Fintype ι'] [∀ s, DecidableEq (Circ s)]
  [∀ s, Fintype (Circ s)] in
/-- The levels of the cancellations at a bigon are closed under the edges. -/
theorem levelsClosed_bigonLevel (hB : ReidemeisterII.IsBigon circ p q a b W A B) {w : X}
    (hw : w ∈ W) {keep : Fin 3} (hkeep : keep = 0 ∨ keep = 2) :
    LevelsClosed circ p q (fun _ => w) (bigonLevel a b keep) := by
  intro v c hc
  unfold bigonLevel
  cases ha : v a with
  | false =>
    cases hb : v b with
    | false => exact Or.inl (by simp)
    | true =>
      rcases hkeep with rfl | rfl
      · exact Or.inl (by simp)
      · have hcb : c ≠ b := fun h => by simp [h, hb] at hc
        refine Or.inr (Or.inl ?_)
        rw [update_of_ne hcb.symm, hb]
        simp
  | true =>
    have hca : c ≠ a := fun h => by simp [h, ha] at hc
    rw [update_of_ne hca.symm, ha]
    cases hb : v b with
    | true =>
      have hcb : c ≠ b := fun h => by simp [h, hb] at hc
      refine Or.inr (Or.inl ?_)
      rw [update_of_ne hcb.symm, hb]
      simp
    | false =>
      by_cases hcb : c = b
      · refine Or.inr (Or.inl ?_)
        rw [hcb, update_self]
        simp
      · rw [update_of_ne (Ne.symm hcb), hb]
        refine Or.inr (Or.inr ⟨by simp, by simp, ?_, ?_, fun x => ?_⟩)
        · exact fun h => (hB.pq_other c hca hcb).1 ((bigon_small_iff hB ha hb hw _).1 h)
        · exact fun h => (hB.pq_other c hca hcb).2 ((bigon_small_iff hB ha hb hw _).1 h)
        · rw [bigon_small_iff hB ha hb hw, bigon_small_iff hB (by rw [update_of_ne hca.symm, ha])
            (by rw [update_of_ne (Ne.symm hcb), hb]) hw]

/-- **The second move in the odd cube.**  At a bigon the homology of the cube of one quantum
degree, in degree `i + 1`, is the homology in degree `i` of its face with `a` resolved by `0` and
`b` by `1`, with the same submodules and the same signed edges. -/
theorem nonempty_homologyEquiv_bigon (hP : IsPointCube circ p q)
    (hsurj : ∀ s, Surjective (circ s)) (hε : IsOddSign R circ p q ε)
    (hB : ReidemeisterII.IsBigon circ p q a b W A B) (f : ι → ι') (hf : Injective f)
    (ext : (ι → Bool) → ι' → Bool) (ext_apply : ∀ t c, ext t (f c) = t c)
    (ext_update : ∀ t c v, ext (update t c v) = update (ext t) (f c) v)
    (hfa : ∀ t, ext t a = false) (hfb : ∀ t, ext t b = true)
    (hcases : ∀ c', c' = a ∨ c' = b ∨ ∃ c, f c = c') (j i : ℤ) :
    Nonempty ((circleCube hP hsurj hε j).Homology (i + 1) ≃ₗ[R]
      ((circleCube hP hsurj hε j).restrictFace f hf ext ext_apply ext_update).Homology i) := by
  classical
  obtain ⟨w, hw⟩ := hB.nonempty
  let L : Fin 3 → (ι' → Bool) → Submodule R (ExteriorAlgebra R (X → R)) := fun keep =>
    levelPart R circ (fun _ => w) j (bigonLevel a b keep)
  have hall : LevelsClosed circ p q (fun _ => w) fun _ => (2 : Fin 3) :=
    fun v c _ => Or.inr (Or.inl rfl)
  have hnone : LevelsClosed circ p q (fun _ => w) fun _ => (0 : Fin 3) :=
    fun v c _ => Or.inl rfl
  have hN := levelsClosed_bigonLevel hB hw (keep := 2) (Or.inr rfl)
  have hK := levelsClosed_bigonLevel hB hw (keep := 0) (Or.inl rfl)
  have hobj : levelPart R circ (fun _ => w) j (fun _ => (2 : Fin 3)) =
      (circleCube hP hsurj hε j).obj := by
    funext v
    rw [levelPart, if_neg (by decide), if_neg (by decide)]
    rfl
  have hbot : levelPart R circ (fun _ => w) j (fun _ => (0 : Fin 3)) = fun _ => ⊥ := by
    funext v
    rw [levelPart, if_pos rfl]
  -- along `a`, both resolved by `0` against the layer of the small circle
  have hQ : (circleCube hP hsurj hε j).RelAcyclic (circleCube hP hsurj hε j).obj (L 2) := by
    rw [← hobj]
    refine relAcyclic_levelPart hP hsurj hε j hall hN a fun v hv => ?_
    cases hb : v b with
    | true =>
      refine Or.inl ⟨?_, ?_⟩ <;> simp [bigonLevel, hv, hb, update_of_ne hB.ne.symm]
    | false =>
      set s := update v a true with hs
      have hsa : s a = true := by simp [hs]
      have hsb : s b = false := by simp [hs, update_of_ne hB.ne.symm, hb]
      have e : update s a false = v := by
        rw [hs, update_idem, update_eq_self_iff]
        exact hv.symm
      have hA : ∀ u ∈ W, circ v u = circ v A := by
        intro u hu
        have := hB.absorb_a s hsa hsb u hu
        rwa [e] at this
      have heq : circ v (p a) = circ v (q a) ∧
          (circ s w = circ s (p a) ∨ circ s w = circ s (q a)) := by
        rcases hB.pq_a with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by rw [hA _ h1, h2], Or.inl ((hB.small s hsa hsb w hw _).2 h1)⟩
        · exact ⟨by rw [hA _ h1, h2], Or.inr ((hB.small s hsa hsb w hw _).2 h1)⟩
      exact Or.inr (Or.inr ⟨rfl, by simp [bigonLevel, hv, hb], rfl,
        by simp [bigonLevel, hsa, hsb], heq.1, heq.2⟩)
  -- along `b`, the small circle labelled by the unit against both resolved by `1`
  have hK0 : (circleCube hP hsurj hε j).RelAcyclic (L 0) fun _ => ⊥ := by
    rw [← hbot]
    refine relAcyclic_levelPart hP hsurj hε j hK hnone b fun v hv => ?_
    cases ha : v a with
    | false =>
      refine Or.inl ⟨?_, ?_⟩ <;> simp [bigonLevel, hv, ha, update_of_ne hB.ne]
    | true =>
      have hne : circ v (p b) ≠ circ v (q b) ∧
          (circ v w = circ v (p b) ∨ circ v w = circ v (q b)) := by
        rcases hB.pq_b with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨fun h => hB.B_notMem (h2 ▸ (hB.small v ha hv _ h1 _).1 h),
            Or.inl ((hB.small v ha hv w hw _).2 h1)⟩
        · exact ⟨fun h => hB.B_notMem (h2 ▸ (hB.small v ha hv _ h1 _).1 h.symm),
            Or.inr ((hB.small v ha hv w hw _).2 h1)⟩
      exact Or.inr (Or.inl ⟨by simp [bigonLevel, ha, hv], rfl,
        by simp [bigonLevel, ha, update_of_ne hB.ne], rfl, hne.1, hne.2⟩)
  have hext : Injective ext := fun t t' h => by
    funext c
    rw [← ext_apply t c, ← ext_apply t' c, h]
  have hfa' : ∀ c, f c ≠ a := fun c h => by
    have := ext_apply (fun _ => true) c
    rw [h, hfa] at this
    exact Bool.noConfusion this
  have hfb' : ∀ c, f c ≠ b := fun c h => by
    have := ext_apply (fun _ => false) c
    rw [h, hfb] at this
    exact Bool.noConfusion this
  have hkept : ∀ t, L 2 (ext t) = (circleCube hP hsurj hε j).obj (ext t) ∧ L 0 (ext t) = ⊥ := by
    intro t
    refine ⟨?_, ?_⟩ <;> simp [L, levelPart, bigonLevel, hfa, hfb, circleCube]
  refine ModCube.nonempty_homologyEquiv_of_face
    (C' := (circleCube hP hsurj hε j).restrictFace f hf ext ext_apply ext_update)
    (fun v => levelPart_le _ j _ v) (hN.isStable hP hsurj hε j) (fun v => ?_) hQ hK0 ext hext f
    hf ext_apply ext_update 1 (fun t => ?_) (fun v hv => ?_) (fun t c hc hcf => ?_)
    (fun _ => LinearMap.id) (fun t x hx => (hkept t).1.le hx)
    (fun t y hy => ⟨y, (hkept t).1.ge hy, rfl⟩) (fun t x _ => ?_) (fun t c _ x _ => rfl) i
  · cases ha : v a <;> cases hb : v b <;> simp [L, levelPart, bigonLevel, ha, hb]
  · have e : (Finset.univ.filter fun c => ext t c = true) =
        insert b ((Finset.univ.filter fun c => t c = true).image f) := by
      ext c
      rcases hcases c with rfl | rfl | ⟨c₀, rfl⟩
      · simp [hfa, hfa', hB.ne]
      · simp [hfb]
      · simp [ext_apply, hfb', hf.eq_iff]
    rw [ModCube.weight, ModCube.weight, e, Finset.card_insert_of_notMem (by simp [hfb']),
      Finset.card_image_of_injective _ hf]
    push_cast
    rfl
  · have hv' : ¬ (v a = false ∧ v b = true) := by
      rintro ⟨ha, hb⟩
      refine hv ⟨fun c => v (f c), funext fun c => ?_⟩
      rcases hcases c with rfl | rfl | ⟨c₀, rfl⟩
      · rw [hfa, ha]
      · rw [hfb, hb]
      · exact ext_apply _ c₀
    cases ha : v a <;> cases hb : v b <;> simp_all [L, levelPart, bigonLevel]
  · have hcb : c = b := by
      rcases hcases c with rfl | rfl | h
      · rw [hfa] at hc; exact Bool.noConfusion hc
      · rfl
      · exact absurd h hcf
    rw [hcb, levelPart, if_pos]
    simp [bigonLevel, hfa, update_of_ne hB.ne]
  · rw [LinearMap.id_apply, (hkept t).2, Submodule.mem_bot]

end KhovanovOdd
