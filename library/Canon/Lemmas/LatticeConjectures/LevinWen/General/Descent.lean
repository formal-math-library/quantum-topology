import Canon.Lemmas.LatticeConjectures.LevinWen.General.FaceNet
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Locality
import Canon.Lemmas.LatticeConjectures.LevinWen.General.ScalarLinear
import Canon.Lemmas.LatticeConjectures.Surface.Segment
import Canon.Lemmas.LatticeConjectures.Surface.Tree
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The descent to the vacuum on a hull

Let `H` be a set of faces in which every cycle modulo two bounds and that leaves out a face of
every component. An operator `P` of the region of `H` that keeps the legs is carried down to the
vacuum: by operators that commute with `P` and `X`, each leg but one in each piece gets the vacuum
label; by face moves, the parent edge of each face does. The other edges form a forest, so the
whole region is in the vacuum state, and `P X P` is a multiple of `P`.

## Main definitions

* `LatticeConjectures.LevinWenNet.regionLabel`: the label of a family of states at a dart.
* `LatticeConjectures.LevinWenNet.legDart`: the leg at the head of a legged boundary dart.

## Main results

* `LatticeConjectures.LevinWenNet.exists_mulVec_single_eq_smul_vacuum`: the faces.
* `LatticeConjectures.LevinWenNet.exists_mul_mul_eq_smul_of_moves`: the descent.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB
open LatticeConjectures.Surface

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [DecidableEq F]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The label that the family of states `y` shows at the dart `d`, read along `dir`. -/
def regionLabel (y : V → State T) (d : D) : M :=
  stateLabel Γ dir (y (Γ.vert d)) d

/-- The leg at the head of a legged boundary dart. -/
def legDart {H : Set F} (b : {b : {d // IsBoundaryDart Γ H d} // IsLegged Γ H b.1}) : D :=
  Γ.rot (Γ.flip b.1.1)

variable {T Γ dir}

omit [DecidableEq D] [Fintype V] [DecidableEq V] [DecidableEq F] in
/-- A leg determines its boundary dart. -/
theorem legDart_injective {H : Set F} : Function.Injective (legDart Γ (H := H)) :=
  fun _ _ h => Subtype.ext (Subtype.ext (Γ.flip.injective (Γ.rot.injective h)))

omit [Fintype V] [DecidableEq F] [DecidableEq D] in
/-- A dart at a vertex of the region has an edge of the set at its vertex. -/
theorem exists_side_of_mem_regionVerts [DecidableEq F] {H : Finset F} {d : D}
    (hd : Γ.vert d ∈ regionVerts Γ H) :
    ∃ e, Γ.vert e = Γ.vert d ∧ Γ.face e ∈ H := by
  simp only [regionVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  obtain ⟨e, he, hv⟩ := hd
  exact ⟨e, hv, he⟩

omit [Fintype V] [DecidableEq D] in
/-- A leg stands at the region and is not glued. -/
theorem legDart_spec {H : Finset F}
    (b : {b : {d // IsBoundaryDart Γ (H : Set F) d} // IsLegged Γ (H : Set F) b.1}) :
    Γ.vert (legDart Γ b) ∈ regionVerts Γ H ∧ legDart Γ b ∉ regionDarts Γ H := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [legDart, regionVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Γ.rot.symm (Γ.flip b.1.1), ?_, ?_⟩
    · rw [face_rot_symm_flip]
      exact b.1.2.1
    · rw [vert_rot_eq Γ, ← vert_rot_eq Γ (Γ.rot.symm (Γ.flip b.1.1)), Equiv.apply_symm_apply]
  · simp only [legDart, regionDarts, Finset.mem_filter, Finset.mem_univ, true_and, face_flip_eq,
      Equiv.symm_apply_apply] at h
    exact h.elim b.2 fun h' => b.1.2.2 (by rwa [face_flip_eq])

variable {H : Finset F} {P X : Matrix (V → State T) (V → State T) ℂ}

omit [Fintype D] [DecidableEq D] [DecidableEq F] in
/-- An operator sends a vector to a multiple of `Ω` if it sends the basis vectors of its support
there. -/
theorem exists_mulVec_eq_smul_of_single {Ω : (V → State T) → ℂ}
    (v : (V → State T) → ℂ)
    (h : ∀ z, v z ≠ 0 → ∃ α : ℂ, P.mulVec (Pi.single z 1) = α • Ω) :
    ∃ α : ℂ, P.mulVec v = α • Ω := by
  classical
  choose α hα using h
  refine ⟨∑ z, if hz : v z = 0 then 0 else v z * α z hz, ?_⟩
  conv_lhs => rw [show v = ∑ z, v z • Pi.single z (1 : ℂ) by
    funext x; simp [Finset.sum_apply, Pi.single_apply]]
  rw [Matrix.mulVec_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mulVec_smul]
  split_ifs with hz
  · rw [hz, zero_smul, zero_smul]
  · rw [hα z hz, smul_smul]

/-- **The faces.** If the legs but the free ones and everything outside show the vacuum, the face
moves carry a family of states to the vacuum under `P`. -/
theorem exists_mulVec_single_eq_smul_vacuum (hΓ : Γ.IsTrivalent)
    (hout : ∀ d, Γ.face d ∈ (H : Set F) →
      ∃ s ∈ Subgroup.closure {Γ.rot, Γ.flip}, Γ.face (s d) ∉ (H : Set F))
    (hcyc : ∀ z : D → ZMod 2, (∀ d, z (Γ.flip d) = z d) →
      (∀ d, z d ≠ 0 → Γ.face d ∈ (H : Set F) ∨ Γ.face (Γ.flip d) ∈ (H : Set F)) →
      (∀ v, ∑ d ∈ Finset.univ.filter (fun d => Γ.vert d = v), z d = 0) →
      ∃ m : F → ZMod 2, (∀ p, p ∉ (H : Set F) → m p = 0) ∧
        ∀ d, z d = m (Γ.face d) + m (Γ.face (Γ.flip d)))
    (hcons : ∀ y d, d ∈ regionDarts Γ H →
      regionLabel T Γ dir y (Γ.flip d) ≠ regionLabel T Γ dir y d → ∀ y', P y' y = 0)
    (hface : ∀ p ∈ H, ∀ d, Γ.face d = p → Γ.face (Γ.flip d) ≠ p → ∀ y,
      ∃ v : (V → State T) → ℂ, P.mulVec (Pi.single y 1) = P.mulVec v ∧
        ∀ z, v z ≠ 0 → regionLabel T Γ dir z d = T.one ∧
          (∀ e, Γ.vert e ∈ regionVerts Γ H → Γ.face e ≠ p → Γ.face (Γ.flip e) ≠ p →
            regionLabel T Γ dir z e = regionLabel T Γ dir y e) ∧
          ∀ w ∉ regionVerts Γ H, z w = y w)
    (htwo : ∀ (y : V → State T) d, regionLabel T Γ dir y (Γ.rot d) = T.one →
      regionLabel T Γ dir y (Γ.rot (Γ.rot d)) = T.one → regionLabel T Γ dir y d = T.one)
    (y₀ : V → State T)
    (hvac : ∀ y : V → State T, ∀ v, (∀ d, Γ.vert d = v → regionLabel T Γ dir y d = T.one) →
      y v = y₀ v)
    {free : Set {b : {d // IsBoundaryDart Γ (H : Set F) d} // IsLegged Γ (H : Set F) b.1}}
    (hfreeX : ∀ x ∈ (fun b => Γ.vert (Γ.flip b.1.1)) '' free,
      ∀ x' ∈ (fun b => Γ.vert (Γ.flip b.1.1)) '' free,
        Joined Γ {d | Γ.face d ∈ (H : Set F) ∨ Γ.face (Γ.flip d) ∈ (H : Set F)} x x' → x = x')
    {y : V → State T} (hy : (∀ b, b ∉ free → regionLabel T Γ dir y (legDart Γ b) = T.one) ∧
      ∀ w ∉ regionVerts Γ H, y w = y₀ w) :
    ∃ α : ℂ, P.mulVec (Pi.single y 1) = α • P.mulVec (Pi.single y₀ 1) := by
  classical
  obtain ⟨rank, par, hinj, hparFace, hrank, -⟩ := exists_parents hout
  set W := regionVerts Γ H with hWdef
  have hparSide : ∀ p ∈ H, Γ.face (Γ.flip (par p)) ≠ p := fun p hp h => by
    have := hrank p hp (by rw [h]; exact hp)
    rw [h] at this
    exact lt_irrefl _ this
  have hparGlued : ∀ p ∈ H, par p ∈ regionDarts Γ H ∧ Γ.vert (par p) ∈ W := fun p hp =>
    ⟨mem_regionDarts_of_mem Γ hp (Or.inl (hparFace p)),
      (isRegion_of_faces Γ H).vert_mem _ (mem_regionDarts_of_mem Γ hp (Or.inl (hparFace p)))⟩
  set Ω : (V → State T) → ℂ := P.mulVec (Pi.single y₀ 1) with hΩdef
  let good : (V → State T) → Prop := fun z =>
    (∀ b, b ∉ free → regionLabel T Γ dir z (legDart Γ b) = T.one) ∧ ∀ w ∉ W, z w = y₀ w
  obtain ⟨N, hN⟩ : ∃ N, ∀ p ∈ H, rank p < N :=
    ⟨H.sup rank + 1, fun p hp => Nat.lt_succ_of_le (Finset.le_sup hp)⟩
  have hfaces : ∀ j k, k + j = N → ∀ y, good y →
      (∀ p ∈ H, rank p < k → regionLabel T Γ dir y (par p) = T.one) →
      ∃ α : ℂ, P.mulVec (Pi.single y 1) = α • Ω := by
    intro j
    induction j with
    | zero =>
      intro k hk y hy hpar'
      by_cases hco : ∀ d ∈ regionDarts Γ H,
          regionLabel T Γ dir y (Γ.flip d) = regionLabel T Γ dir y d
      · refine ⟨1, ?_⟩
        have hall : ∀ d, Γ.vert d ∈ W → regionLabel T Γ dir y d = T.one := by
          intro d hd
          obtain ⟨e, hev, heH⟩ := exists_side_of_mem_regionVerts hd
          refine mem_of_two_of_three hΓ hcyc hparFace hrank
            (P := {x | Γ.vert x ∈ W → regionLabel T Γ dir y x = T.one})
            (fun x hx hxH => fun _ => ?_)
            (fun p hp _ => hpar' p hp (by have := hN p hp; omega))
            hfreeX (fun x x' hxx' hx' hxH hxH' hxX _ => ?_)
            (fun x x' _ _ h1 h2 hxW => ?_) d e hev (Or.inl heH) hd
          · have hg : x ∈ regionDarts Γ H := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxH⟩
            exact (hco x hg).trans (hx ((isRegion_of_faces Γ H).vert_mem x hg))
          · obtain ⟨b, rfl⟩ := exists_legged_of_leg hΓ hxH hxH' hxx' hx'
            refine hy.1 b fun hbf => hxX ⟨b, hbf, ?_⟩
            exact (vert_rot_eq Γ _).symm
          · exact htwo y x (h1 (by rwa [vert_rot_eq Γ]))
              (h2 (by rwa [vert_rot_eq Γ, vert_rot_eq Γ]))
        have hy0 : y = y₀ := funext fun v => by
          by_cases hv : v ∈ W
          · exact hvac y v fun d hd => hall d (hd ▸ hv)
          · exact hy.2 v hv
        rw [hy0, one_smul]
      · push Not at hco
        obtain ⟨d, hd, hne⟩ := hco
        exact ⟨0, by
          rw [zero_smul, Matrix.mulVec_single_one]
          exact funext fun y' => hcons y d hd hne y'⟩
    | succ j ih =>
      intro k hk y hy hpar'
      by_cases hp : ∃ p ∈ H, rank p = k
      · obtain ⟨p, hpH, hpk⟩ := hp
        obtain ⟨v, hv, hsupp⟩ := hface p hpH (par p) (hparFace p) (hparSide p hpH) y
        rw [hv]
        refine exists_mulVec_eq_smul_of_single v fun z hvz => ?_
        obtain ⟨h1, h2, h3⟩ := hsupp z hvz
        have hzp : ∀ q ∈ H, rank q < k + 1 → regionLabel T Γ dir z (par q) = T.one := by
          intro q hq hqk
          rcases eq_or_ne q p with rfl | hqp
          · exact h1
          have hlt : rank q < k := by
            rcases Nat.lt_or_ge (rank q) k with h | h
            · exact h
            · exact absurd (hinj hq hpH (by omega)) hqp
          rw [h2 _ (hparGlued q hq).2 (by rw [hparFace]; exact hqp) fun e => ?_]
          · exact hpar' q hq hlt
          · have hlt' := hrank q hq (by rw [e]; exact hpH)
            rw [e] at hlt'
            omega
        exact ih (k + 1) (by omega) z
          ⟨fun b hb => by
            obtain ⟨s1, s2⟩ := legDart_spec (H := H) b
            rw [h2 _ s1
              (fun e => s2 (mem_regionDarts_of_mem Γ hpH (Or.inl e)))
              (fun e => s2 (mem_regionDarts_of_mem Γ hpH
                (Or.inr (by rwa [← face_flip_eq]))))]
            exact hy.1 b hb,
          fun w hw => (h3 w hw).trans (hy.2 w hw)⟩ hzp
      · push Not at hp
        exact ih (k + 1) (by omega) y hy fun q hq hqk =>
          hpar' q hq (lt_of_le_of_ne (Nat.le_of_lt_succ hqk) (hp q hq))
  exact hfaces N 0 (Nat.zero_add N) y hy fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- Finitely many points can be numbered so that every step that lowers the distance raises the
number. -/
theorem exists_injective_lt_of_dist {ι : Type*} [Finite ι] (next : ι → ι) (dist : ι → ℕ) :
    ∃ (g : ι → ℕ) (N : ℕ), (∀ b, g b < N) ∧ Function.Injective g ∧
      ∀ b, dist (next b) < dist b → g b < g (next b) := by
  obtain ⟨n, ⟨idx⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨m, hm⟩ : ∃ m, ∀ b, dist b ≤ m :=
    ⟨Finset.univ.sup fun i => dist (idx.symm i), fun b => by
      simpa using Finset.le_sup (f := fun i => dist (idx.symm i)) (Finset.mem_univ (idx b))⟩
  refine ⟨fun b => (m - dist b) * (n + 1) + (idx b).val, (m + 1) * (n + 1), fun b => ?_,
    fun b b' h => ?_, fun b h1 => ?_⟩
  · beta_reduce
    have h1 : (m - dist b) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 := (idx b).isLt
    rw [Nat.succ_mul]
    omega
  · apply idx.injective
    apply Fin.ext
    have := congrArg (· % (n + 1)) h
    simpa [Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (idx b).isLt),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (idx b').isLt)] using this
  · beta_reduce
    have h2 := hm b
    have h3 := (idx b).isLt
    have h4 : (m - dist b + 1) * (n + 1) ≤ (m - dist (next b)) * (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h4
    omega

/-- An operator of the region that keeps the legs keeps the vacuum outside and on the legs but the
free ones. -/
theorem vacuum_of_mulVec_ne_zero
    {free : Set {b : {d // IsBoundaryDart Γ (H : Set F) d} // IsLegged Γ (H : Set F) b.1}}
    {y₀ : V → State T} {A : Matrix (V → State T) (V → State T) ℂ}
    (hA : IsLocalOn (regionVerts Γ H) A)
    (hAk : ∀ y' y, A y' y ≠ 0 → ∀ d, Γ.vert d ∈ regionVerts Γ H → d ∉ regionDarts Γ H →
      regionLabel T Γ dir y' d = regionLabel T Γ dir y d) {v : (V → State T) → ℂ}
    (hv : ∀ x, v x ≠ 0 → (∀ b, b ∉ free → regionLabel T Γ dir x (legDart Γ b) = T.one) ∧
      ∀ w ∉ regionVerts Γ H, x w = y₀ w) {z : V → State T} (hz : A.mulVec v z ≠ 0) :
    (∀ b, b ∉ free → regionLabel T Γ dir z (legDart Γ b) = T.one) ∧
      ∀ w ∉ regionVerts Γ H, z w = y₀ w := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ x, A z x * v x ≠ 0 from hz)
  obtain ⟨hxA, hxv⟩ := mul_ne_zero_iff.1 hx
  obtain ⟨hleg, hout⟩ := hv x hxv
  exact ⟨fun b hb => (hAk z x hxA _ (legDart_spec b).1 (legDart_spec b).2).trans (hleg b hb),
    fun w hw => (hA.1 z x hxA w hw).trans (hout w hw)⟩

omit [Fintype D] [DecidableEq D] [DecidableEq F] in
/-- A basis vector is overwritten from any basis vector with the same states on `W`. -/
theorem overwrite_mulVec_single_ite (W : Finset V) (y y₀ : V → State T) :
    (overwrite W y).mulVec (Pi.single (fun v => if v ∈ W then y v else y₀ v) (1 : ℂ)) =
      Pi.single y 1 := by
  classical
  rw [Matrix.mulVec_single_one]
  funext z
  change overwrite W y z _ = _
  have hyy : (fun v => if v ∈ W then (if v ∈ W then y v else y₀ v) else y v) = y :=
    funext fun v => by by_cases hv : v ∈ W <;> simp [hv]
  simp only [overwrite, Matrix.of_apply, hyy, Pi.single_apply]

/-- **The descent.** With face moves and leg moves on a hull, `P X P` is a multiple of `P`. -/
theorem exists_mul_mul_eq_smul_of_moves (hΓ : Γ.IsTrivalent)
    (hout : ∀ d, Γ.face d ∈ (H : Set F) →
      ∃ s ∈ Subgroup.closure {Γ.rot, Γ.flip}, Γ.face (s d) ∉ (H : Set F))
    (hcyc : ∀ z : D → ZMod 2, (∀ d, z (Γ.flip d) = z d) →
      (∀ d, z d ≠ 0 → Γ.face d ∈ (H : Set F) ∨ Γ.face (Γ.flip d) ∈ (H : Set F)) →
      (∀ v, ∑ d ∈ Finset.univ.filter (fun d => Γ.vert d = v), z d = 0) →
      ∃ m : F → ZMod 2, (∀ p, p ∉ (H : Set F) → m p = 0) ∧
        ∀ d, z d = m (Γ.face d) + m (Γ.face (Γ.flip d)))
    (hPloc : IsLocalOn (regionVerts Γ H) P) (hXloc : IsLocalOn (regionVerts Γ H) X)
    (hPkeep : ∀ y' y, P y' y ≠ 0 → ∀ d, Γ.vert d ∈ regionVerts Γ H → d ∉ regionDarts Γ H →
      regionLabel T Γ dir y' d = regionLabel T Γ dir y d)
    (hXkeep : ∀ y' y, X y' y ≠ 0 → ∀ d, Γ.vert d ∈ regionVerts Γ H → d ∉ regionDarts Γ H →
      regionLabel T Γ dir y' d = regionLabel T Γ dir y d)
    (hcons : ∀ y d, d ∈ regionDarts Γ H →
      regionLabel T Γ dir y (Γ.flip d) ≠ regionLabel T Γ dir y d → ∀ y', P y' y = 0)
    (hface : ∀ p ∈ H, ∀ d, Γ.face d = p → Γ.face (Γ.flip d) ≠ p → ∀ y,
      ∃ v : (V → State T) → ℂ, P.mulVec (Pi.single y 1) = P.mulVec v ∧
        ∀ z, v z ≠ 0 → regionLabel T Γ dir z d = T.one ∧
          (∀ e, Γ.vert e ∈ regionVerts Γ H → Γ.face e ≠ p → Γ.face (Γ.flip e) ≠ p →
            regionLabel T Γ dir z e = regionLabel T Γ dir y e) ∧
          ∀ w ∉ regionVerts Γ H, z w = y w)
    (hleg : ∀ b : {b : {d // IsBoundaryDart Γ (H : Set F) d} // IsLegged Γ (H : Set F) b.1},
      nextLegged hΓ b ≠ b → ∀ y,
      ∃ w ∈ Submodule.span ℂ {x | ∃ (S : Matrix (V → State T) (V → State T) ℂ) (z : V → State T),
          Commute P S ∧ Commute X S ∧ regionLabel T Γ dir z (legDart Γ b) = T.one ∧
          (∀ e, Γ.vert e ∈ regionVerts Γ H → e ∉ regionDarts Γ H → e ≠ legDart Γ b →
            e ≠ legDart Γ (nextLegged hΓ b) →
              regionLabel T Γ dir z e = regionLabel T Γ dir y e) ∧
          x = S.mulVec (Pi.single z 1)},
        P.mulVec (Pi.single y 1) = P.mulVec w)
    (htwo : ∀ (y : V → State T) d, regionLabel T Γ dir y (Γ.rot d) = T.one →
      regionLabel T Γ dir y (Γ.rot (Γ.rot d)) = T.one → regionLabel T Γ dir y d = T.one)
    (y₀ : V → State T) (hy₀ : ∀ d, regionLabel T Γ dir y₀ d = T.one)
    (hvac : ∀ y : V → State T, ∀ v, (∀ d, Γ.vert d = v → regionLabel T Γ dir y d = T.one) →
      y v = y₀ v) :
    ∃ c : ℂ, P * X * P = c • P := by
  classical
  obtain ⟨free, dist, hfreeX, -, hdist⟩ := exists_free_legs hΓ hcyc
  set W := regionVerts Γ H with hWdef
  -- the configurations with the vacuum outside and on all legs but the free ones
  let good : (V → State T) → Prop := fun z =>
    (∀ b, b ∉ free → regionLabel T Γ dir z (legDart Γ b) = T.one) ∧ ∀ w ∉ W, z w = y₀ w
  let U : Submodule ℂ ((V → State T) → ℂ) :=
    ⨅ z : {z // ¬ good z}, LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) z.1)
  have hmemU : ∀ {v : (V → State T) → ℂ}, v ∈ U ↔ ∀ z, v z ≠ 0 → good z := by
    intro v
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
    exact ⟨fun h z hz => by_contra fun hg => hz (h ⟨z, hg⟩),
      fun h z => by_contra fun hv => z.2 (h z.1 hv)⟩
  have hkeepU : ∀ A : Matrix (V → State T) (V → State T) ℂ, IsLocalOn W A →
      (∀ y' y, A y' y ≠ 0 → ∀ d, Γ.vert d ∈ W → d ∉ regionDarts Γ H →
        regionLabel T Γ dir y' d = regionLabel T Γ dir y d) →
      ∀ v ∈ U, A.mulVecLin v ∈ U := fun A hA hAk v hv => hmemU.2 fun z hz =>
    vacuum_of_mulVec_ne_zero hA hAk (hmemU.1 hv) (by rwa [Matrix.mulVecLin_apply] at hz)
  set Ω : (V → State T) → ℂ := P.mulVec (Pi.single y₀ 1) with hΩdef
  have hy₀U : Pi.single y₀ (1 : ℂ) ∈ U := hmemU.2 fun z hz => by
    rcases eq_or_ne z y₀ with rfl | h
    · exact ⟨fun b _ => hy₀ _, fun _ _ => rfl⟩
    · exact absurd (Pi.single_eq_of_ne h 1) hz
  -- the faces
  have hline : ∀ u ∈ U, ∃ α : ℂ, P.mulVecLin u = α • Ω := fun u hu =>
    exists_mulVec_eq_smul_of_single u fun z huz =>
      exists_mulVec_single_eq_smul_vacuum hΓ hout hcyc hcons hface htwo y₀ hvac hfreeX
        (hmemU.1 hu z huz)
  obtain ⟨c, hc⟩ := exists_scalar_of_line hline
    (by rw [hΩdef, ← Matrix.mulVecLin_apply]; exact hkeepU P hPloc hPkeep _ hy₀U)
    (hkeepU X hXloc hXkeep)
  -- the legs, in the order of the distance to the free ones
  have hcomm : ∀ {A S : Matrix (V → State T) (V → State T) ℂ}, Commute A S → ∀ v,
      A.mulVecLin (S.mulVecLin v) = S.mulVecLin (A.mulVecLin v) := fun hAS v => by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAS.eq]
  obtain ⟨g, N, hg, hginj, hnext'⟩ := exists_injective_lt_of_dist (nextLegged hΓ) dist
  have hgnext : ∀ b, b ∉ free → g b < g (nextLegged hΓ b) := fun b hb =>
    hnext' b (Nat.lt_of_succ_le (hdist b hb).le)
  have hlegs : ∀ j k, k + j = N → ∀ y,
      (∀ b, b ∉ free → g b < k → regionLabel T Γ dir y (legDart Γ b) = T.one) →
      Pi.single y (1 : ℂ) ∈ scalarPart P.mulVecLin X.mulVecLin c := by
    intro j
    induction j with
    | zero =>
      intro k hk y hy
      let y' : V → State T := fun v => if v ∈ W then y v else y₀ v
      have hy'U : Pi.single y' (1 : ℂ) ∈ U := hmemU.2 fun z hz => by
        rcases eq_or_ne z y' with rfl | h
        · refine ⟨fun b hb => ?_, fun w hw => if_neg hw⟩
          have hb' : y' (Γ.vert (legDart Γ b)) = y (Γ.vert (legDart Γ b)) :=
            if_pos (legDart_spec b).1
          rw [regionLabel, hb']
          exact hy b hb (by have := hg b; omega)
        · exact absurd (Pi.single_eq_of_ne h 1) hz
      rw [← overwrite_mulVec_single_ite W y y₀, ← Matrix.mulVecLin_apply]
      exact apply_mem_scalarPart (hcomm (hPloc.commute_overwrite y))
        (hcomm (hXloc.commute_overwrite y)) (mem_scalarPart.2 (hc _ hy'U))
    | succ j ih =>
      intro k hk y hy
      by_cases hb : ∃ b, b ∉ free ∧ g b = k
      · obtain ⟨b, hbf, hbk⟩ := hb
        have hnext : nextLegged hΓ b ≠ b := fun e => by
          have := hgnext b hbf
          rw [e] at this
          exact lt_irrefl _ this
        obtain ⟨w, hw, hyw⟩ := hleg b hnext y
        have hwG : w ∈ scalarPart P.mulVecLin X.mulVecLin c := by
          refine Submodule.span_le.2 ?_ hw
          rintro _ ⟨S, z, hSP, hSX, hz1, hz2, rfl⟩
          rw [SetLike.mem_coe, ← Matrix.mulVecLin_apply]
          refine apply_mem_scalarPart (hcomm hSP) (hcomm hSX)
            (ih (k + 1) (by omega) z fun b' hb' hk' => ?_)
          rcases eq_or_ne b' b with rfl | hne
          · exact hz1
          have hlt : g b' < k := by
            rcases Nat.lt_or_ge (g b') k with h | h
            · exact h
            · exact absurd (hginj (show g b' = g b by omega)) hne
          rw [hz2 _ (legDart_spec b').1 (legDart_spec b').2
            (fun e => hne (legDart_injective e)) fun e => ?_]
          · exact hy b' hb' hlt
          · have := hgnext b hbf
            rw [← legDart_injective e] at this
            omega
        rw [mem_scalarPart] at hwG ⊢
        simp only [Matrix.mulVecLin_apply] at hwG ⊢
        rw [hyw]
        exact hwG
      · push Not at hb
        exact ih (k + 1) (by omega) y fun b hb' hk' =>
          hy b hb' (lt_of_le_of_ne (Nat.le_of_lt_succ hk') (hb b hb'))
  refine ⟨c, Matrix.ext_of_mulVec_single fun y => ?_⟩
  have h := mem_scalarPart.1 (hlegs _ 0 (Nat.zero_add _) y fun _ _ h =>
      absurd h (Nat.not_lt_zero _))
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.smul_mulVec, mul_assoc] using h

end LatticeConjectures.LevinWenNet
