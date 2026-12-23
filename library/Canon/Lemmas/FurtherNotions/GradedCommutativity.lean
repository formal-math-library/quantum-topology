import Canon.Lemmas.FurtherTheory.StolzTeichner.LoopProduct
import Canon.Lemmas.FurtherNotions.TopologicalWedge

/-!
# Graded commutativity of the homotopy of a commutative ring spectrum

A permutation of the coordinates of the cube, or of the level, multiplies the stable class of a loop
in an orthogonal spectrum by its sign. Hence the homotopy groups of a commutative orthogonal ring
spectrum form a graded commutative ring.

## Main results

* `FurtherNotions.naiveClass_mulLoop_comm`: `x y = (-1)^(kl) y x` for `x ∈ π_k R` and `y ∈ π_l R`.
-/

open CategoryTheory Limits OnePoint SymmetricSpectrum
open FurtherTheory FurtherTheory.StableConjugation
open scoped unitInterval Matrix

noncomputable section

namespace FurtherNotions

namespace StableSign

/-- The coordinate of the circle is odd. -/
theorem circleCoord_symm (t : I) :
    circleCoord.1 (σ t) = OnePoint.map (fun v => -v) (circleCoord.1 t) := by
  have key (t : I) (v : Fin 1 → ℝ) (h : circleCoord.1 t = (v : sphere 1)) :
      circleCoord.1 (σ t) = ((-v : Fin 1 → ℝ) : sphere 1) := by
    have hv (w : Fin 1 → ℝ) : w = fun _ => w 0 := funext fun i => congrArg w (Subsingleton.elim i 0)
    rw [hv v] at h
    rw [hv (-v)]
    obtain ⟨⟨h0, h1⟩, h2⟩ := (circleCoord_eq_coe_iff t _).1 h
    have e0 : (simplexPoint (σ t)).1 0 = (simplexPoint t).1 1 := by
      change (1 : ℝ) - (1 - (1 - t)) = 1 - t
      ring
    have e1 : (simplexPoint (σ t)).1 1 = (simplexPoint t).1 0 := by
      change (1 : ℝ) - (1 - t) = 1 - (1 - t)
      ring
    refine (circleCoord_eq_coe_iff _ _).2 ⟨⟨e0 ▸ h1, e1 ▸ h0⟩, ?_⟩
    change (simplexPoint (σ t)).1 0 / (simplexPoint (σ t)).1 1 -
      (simplexPoint (σ t)).1 1 / (simplexPoint (σ t)).1 0 = -v 0
    rw [e0, e1, ← h2]
    exact (neg_sub _ _).symm
  generalize hx : circleCoord.1 t = x
  induction x using OnePoint.rec with
  | coe v => exact key t v hx
  | infty =>
    generalize hy : circleCoord.1 (σ t) = y
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have h := key (σ t) w hy
      rw [unitInterval.symm_symm, hx] at h
      exact absurd h (infty_ne_coe _)

/-- The reflection of the last coordinate. -/
theorem cubeToSphere_symm_last {d : ℕ} (D : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (hD : D.1 = Matrix.diagonal (Function.update 1 (Fin.last d) (-1))) (t : Fin (d + 1) → I) :
    cubeToSphere d (fun j => if j = Fin.last d then σ (t (Fin.last d)) else t j) =
      OnePoint.map (D.1 *ᵥ ·) (cubeToSphere d t) := by
  generalize hx : cubeToSphere d t = x
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨i, hi⟩ := (cubeToSphere_eq_infty_iff d t).1 hx
    refine (cubeToSphere_eq_infty_iff d _).2 ⟨i, ?_⟩
    by_cases h : i = Fin.last d
    · subst h
      simpa [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm] using hi
    · simpa [h] using hi
  | coe a =>
    refine (cubeToSphere_eq_coe_iff d _ _).2 fun i => ?_
    have ha := (cubeToSphere_eq_coe_iff d _ _).1 hx i
    simp only [hD, Matrix.mulVec_diagonal, Function.update_apply]
    by_cases h : i = Fin.last d
    · subst h
      rw [if_pos rfl, if_pos rfl, circleCoord_symm, ha, neg_one_mul]
      rfl
    · rw [if_neg h, if_neg h, Pi.one_apply, one_mul, ha]

/-- The composites of a map of the sphere with the ends of a path of orthogonal matrices are
homotopic. -/
theorem mk_eq_mk_of_source {Z : Type} [TopologicalSpace Z] {z : Z} {d : ℕ}
    (f : C(sphere (d + 1), Z)) (hf : f ∞ = z) (γ : C(I, Matrix.orthogonalGroup (Fin (d + 1)) ℝ))
    (p q : GenLoop (Fin (d + 1)) Z z)
    (hp : ∀ t, p t = f (OnePoint.map ((γ 0).1 *ᵥ ·) (cubeToSphere d t)))
    (hq : ∀ t, q t = f (OnePoint.map ((γ 1).1 *ᵥ ·) (cubeToSphere d t))) :
    (⟦p⟧ : HomotopyGroup (Fin (d + 1)) Z z) = ⟦q⟧ := by
  refine Quotient.sound ⟨{
    toFun := fun r => f (OnePoint.map ((γ r.1).1 *ᵥ ·) (cubeToSphere d r.2))
    continuous_toFun := f.continuous.comp ((continuous_map_mulVec (d + 1)).comp
      ((γ.continuous.comp continuous_fst).prodMk ((cubeToSphere d).continuous.comp continuous_snd)))
    map_zero_left := fun t => (hp t).symm
    map_one_left := fun t => (hq t).symm
    prop' := fun r t ht => ?_ }⟩
  change f (OnePoint.map ((γ r).1 *ᵥ ·) (cubeToSphere d t)) = _
  rw [(cubeToSphere_eq_infty_iff d t).2 ht]
  exact hf.trans (p.2 t ht).symm

/-- The images of a loop under the ends of a path of orthogonal matrices are homotopic. -/
theorem mk_eq_mk_of_target (X : OrthogonalSpectrum.{0}) {d e : ℕ}
    (r p q : GenLoop (Fin d) (X.X e) (X.base e)) (γ : C(I, Matrix.orthogonalGroup (Fin e) ℝ))
    (hp : ∀ t, p t = X.act e (γ 0) (r t)) (hq : ∀ t, q t = X.act e (γ 1) (r t)) :
    (⟦p⟧ : HomotopyGroup (Fin d) (X.X e) (X.base e)) = ⟦q⟧ := by
  refine Quotient.sound ⟨{
    toFun := fun s => X.act e (γ s.1) (r s.2)
    continuous_toFun := (X.continuous_act e).comp
      ((γ.continuous.comp continuous_fst).prodMk (r.1.continuous.comp continuous_snd))
    map_zero_left := fun t => (hp t).symm
    map_one_left := fun t => (hq t).symm
    prop' := fun s t ht => ?_ }⟩
  exact ((congrArg (X.act e (γ s)) (r.2 t ht)).trans (X.act_base e _)).trans (p.2 t ht).symm

/-- After one stabilisation, the exchange of two coordinates of the cube is the reversal of the new
coordinate. -/
theorem mk_stabilize_comp_swap (X : OrthogonalSpectrum.{0}) {d e : ℕ} {i j : Fin d} (hij : i ≠ j)
    (p q : GenLoop (Fin d) (X.X e) (X.base e)) (h : ∀ t, q t = p (t ∘ Equiv.swap i j)) :
    (⟦stabilize X q⟧ : HomotopyGroup (Fin (d + 1)) (X.X (e + 1)) (X.base (e + 1))) =
      ⟦GenLoop.symmAt (Fin.last d) (stabilize X p)⟧ := by
  obtain ⟨f, hf, hp⟩ := exists_eq_comp (stabilize X p)
  have hne := fun i : Fin d => (Fin.castSucc_lt_last i).ne
  obtain ⟨γ, h₀, h₁⟩ := exists_path ((Fin.castSucc_injective d).ne hij) (hne i) (hne j)
  have hlast : Equiv.swap i.castSucc j.castSucc (Fin.last d) = Fin.last d :=
    Equiv.swap_apply_of_ne_of_ne (hne i).symm (hne j).symm
  have hcast : ∀ k : Fin d, Equiv.swap i.castSucc j.castSucc k.castSucc =
      (Equiv.swap i j k).castSucc := fun k => ((Fin.castSucc_injective d).map_swap i j k).symm
  refine mk_eq_mk_of_source f hf γ _ _ (fun t => ?_) fun t => ?_
  · have e : OnePoint.map ((γ 0).1 *ᵥ ·) (cubeToSphere d t) =
        cubeToSphere d (t ∘ Equiv.swap i.castSucc j.castSucc) := by
      rw [cubeToSphere_comp_perm, h₀]
      congr 1
      funext a
      exact Matrix.permMatrix_mulVec _
    have hi : Fin.init (t ∘ Equiv.swap i.castSucc j.castSucc) = Fin.init t ∘ Equiv.swap i j :=
      funext fun k => congrArg t (hcast k)
    rw [e, ← hp, stabilize_apply, stabilize_apply, hi, Function.comp_apply, hlast, h]
  · rw [← cubeToSphere_symm_last (γ 1) h₁, ← hp]
    rfl

/-- After one stabilisation, the exchange of two coordinates of the level is the reversal of the new
coordinate of the cube. -/
theorem mk_stabilize_act_swap (X : OrthogonalSpectrum.{0}) {d e : ℕ} {i j : Fin e} (hij : i ≠ j)
    (C : Matrix.orthogonalGroup (Fin e) ℝ)
    (hC : (C : Matrix (Fin e) (Fin e) ℝ) = (Equiv.swap i j).permMatrix ℝ)
    (p q : GenLoop (Fin d) (X.X e) (X.base e)) (h : ∀ t, q t = X.act e C (p t)) :
    (⟦stabilize X q⟧ : HomotopyGroup (Fin (d + 1)) (X.X (e + 1)) (X.base (e + 1))) =
      ⟦GenLoop.symmAt (Fin.last d) (stabilize X p)⟧ := by
  have hne := fun i : Fin e => (Fin.castSucc_lt_last i).ne
  obtain ⟨γ, h₀, h₁⟩ := exists_path ((Fin.castSucc_injective e).ne hij) (hne i) (hne j)
  have hlast : Equiv.swap i.castSucc j.castSucc (Fin.last e) = Fin.last e :=
    Equiv.swap_apply_of_ne_of_ne (hne i).symm (hne j).symm
  have hcast : ∀ k : Fin e, Equiv.swap i.castSucc j.castSucc k.castSucc =
      (Equiv.swap i j k).castSucc := fun k => ((Fin.castSucc_injective e).map_swap i j k).symm
  have hN : ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 := rfl
  refine mk_eq_mk_of_target X (stabilize X p) _ _ γ (fun t => ?_) fun t => ?_
  · rw [stabilize_apply, stabilize_apply, h]
    refine Eq.trans ?_ (X.σ_equivariant e 1 (e + 1) rfl C 1 (γ 0) ?_ _ _)
    · congr 1
      have h1 : ((1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).mulVec = id :=
        funext Matrix.one_mulVec
      rw [h1, OnePoint.map_id, id]
    · have hs : ∀ {m : ℕ} (s : Equiv.Perm (Fin m)) a b,
          s.permMatrix ℝ a b = if s a = b then 1 else 0 := fun s a b => by
        simp [PEquiv.toMatrix_apply, Equiv.Perm.permMatrix]
      refine eq_blockSum (fun a b => ?_) (fun a => ?_) (fun b => ?_) ?_
      · simp only [h₀, hC, hs, hcast, Fin.castSucc_inj]
      · rw [h₀, hs, hcast, if_neg (hne _)]
      · rw [h₀, hs, hlast, if_neg (hne _).symm]
      · rw [h₀, hs, hlast, if_pos rfl]
        rfl
  · have hσ := X.σ_equivariant e 1 (e + 1) rfl 1 (-1) (γ 1) (by
      refine eq_blockSum (fun a b => ?_) (fun a => ?_) (fun b => ?_) ?_
      · rw [h₁]
        simp [Matrix.diagonal_apply, Matrix.one_apply, hne]
      · rw [h₁, Matrix.diagonal_apply_ne _ (hne a)]
      · rw [h₁, Matrix.diagonal_apply_ne _ (hne b).symm]
      · rw [h₁, Matrix.diagonal_apply_eq, Function.update_self, hN, Matrix.neg_apply,
          Matrix.one_apply_eq])
    rw [stabilize_apply, ← hσ, X.act_one]
    have h2 : GenLoop.symmAt (Fin.last d) (stabilize X p) t =
        stabilize X p fun j => if j = Fin.last d then σ (t (Fin.last d)) else t j := rfl
    have h3 : Fin.init (fun j => if j = Fin.last d then σ (t (Fin.last d)) else t j) =
        Fin.init t := funext fun k => if_neg (Fin.castSucc_lt_last k).ne
    rw [h2, stabilize_apply, h3, if_pos rfl, circleCoord_symm]
    refine congrArg (X.σ e 1 (e + 1) rfl _) (congrArg (OnePoint.map · _) ?_)
    funext v
    rw [hN, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- The class of a reversed loop is the negative of the class. -/
theorem naiveClass_symmAt (X : OrthogonalSpectrum.{0}) (k : ℤ) {d e : ℕ} (hd : (d : ℤ) = k + e)
    (he : (-k).toNat + 2 ≤ e) (i : Fin d) (p : GenLoop (Fin d) (X.X e) (X.base e)) :
    X.naiveClass k hd he ⟦GenLoop.symmAt i p⟧ = -X.naiveClass k hd he ⟦p⟧ := by
  obtain ⟨j, rfl⟩ : ∃ j, e = (-k).toNat + j + 2 := ⟨e - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + j + 2 := by omega
  refine (naiveClass_eq X k j hd he _).trans
    (Eq.trans ?_ (congrArg Neg.neg (naiveClass_eq X k j hd he ⟦p⟧)).symm)
  let a : (X.naiveLevels k).obj j := Additive.ofMul ⟦p⟧
  refine (congrArg (colimit.ι (X.naiveLevels k) j) (a₂ := -a) ?_).trans
    (map_neg (colimit.ι (X.naiveLevels k) j).hom a)
  exact congrArg Additive.ofMul (HomotopyGroup.inv_spec (i := i) (p := p)).symm

/-- Permuting the coordinates of the cube multiplies the stable class by the sign. -/
theorem naiveClass_comp_perm (X : OrthogonalSpectrum.{0}) (k : ℤ) {d e : ℕ} (hd : (d : ℤ) = k + e)
    (he : (-k).toNat + 2 ≤ e) (s : Equiv.Perm (Fin d)) (p q : GenLoop (Fin d) (X.X e) (X.base e))
    (h : ∀ t, q t = p (t ∘ s)) :
    X.naiveClass k hd he ⟦q⟧ = Equiv.Perm.sign s • X.naiveClass k hd he ⟦p⟧ := by
  induction s using Equiv.Perm.swap_induction_on generalizing q with
  | one => rw [show q = p from GenLoop.ext _ _ h, Equiv.Perm.sign_one, one_smul]
  | swap_mul s i j hij ih =>
    let r : GenLoop (Fin d) (X.X e) (X.base e) :=
      ⟨⟨fun t => p (t ∘ s), p.1.continuous.comp (continuous_pi fun k => continuous_apply (s k))⟩,
        fun t ⟨k, hk⟩ => p.2 _ ⟨s.symm k, by simpa using hk⟩⟩
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, mul_smul, ← ih r fun _ => rfl,
      Units.neg_smul, one_smul, ← naiveClass_stabilize, ← naiveClass_stabilize X k hd he r,
      mk_stabilize_comp_swap X hij r q h]
    exact naiveClass_symmAt X k _ _ _ _

/-- Permuting the coordinates of the level multiplies the stable class by the sign. -/
theorem naiveClass_act_perm (X : OrthogonalSpectrum.{0}) (k : ℤ) {d e : ℕ} (hd : (d : ℤ) = k + e)
    (he : (-k).toNat + 2 ≤ e) (s : Equiv.Perm (Fin e)) (C : Matrix.orthogonalGroup (Fin e) ℝ)
    (hC : (C : Matrix (Fin e) (Fin e) ℝ) = s.permMatrix ℝ)
    (p q : GenLoop (Fin d) (X.X e) (X.base e)) (h : ∀ t, q t = X.act e C (p t)) :
    X.naiveClass k hd he ⟦q⟧ = Equiv.Perm.sign s • X.naiveClass k hd he ⟦p⟧ := by
  have hO : ∀ s : Equiv.Perm (Fin e), s.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin e) ℝ := by
    intro s
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  induction s using Equiv.Perm.swap_induction_on generalizing C p with
  | one =>
    have h1 : C = 1 := Subtype.ext (hC.trans Matrix.permMatrix_one)
    have e : q = p := GenLoop.ext _ _ fun t => by rw [h, h1, X.act_one]
    rw [e, Equiv.Perm.sign_one, one_smul]
  | swap_mul s i j hij ih =>
    let D : Matrix.orthogonalGroup (Fin e) ℝ := ⟨_, hO (Equiv.swap i j)⟩
    let E : Matrix.orthogonalGroup (Fin e) ℝ := ⟨_, hO s⟩
    let r : GenLoop (Fin d) (X.X e) (X.base e) :=
      ⟨⟨fun t => X.act e D (p t), (X.continuous_act e).comp
        (continuous_const.prodMk p.1.continuous)⟩,
        fun t ht => (congrArg (X.act e D) (p.2 t ht)).trans (X.act_base e D)⟩
    have hED : C = E * D := Subtype.ext (hC.trans (Matrix.permMatrix_mul _ _))
    rw [ih E rfl r fun t => (h t).trans (hED ▸ X.act_mul e E D (p t)), Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hij, neg_one_mul, Units.neg_smul, ← smul_neg,
      ← naiveClass_stabilize X k hd he r, ← naiveClass_stabilize X k hd he p,
      mk_stabilize_act_swap X hij D rfl p r fun _ => rfl]
    exact congrArg _ (naiveClass_symmAt X k _ _ _ _)

/-- Loops with the same values have the same stable class. -/
theorem naiveClass_congr {X : OrthogonalSpectrum.{0}} {k : ℤ} {a a' b b' : ℕ} (ha : a = a')
    (hb : b = b') {hd : (a : ℤ) = k + b} {he : (-k).toNat + 2 ≤ b} {hd' : (a' : ℤ) = k + b'}
    {he' : (-k).toNat + 2 ≤ b'} (p : GenLoop (Fin a) (X.X b) (X.base b))
    (p' : GenLoop (Fin a') (X.X b') (X.base b'))
    (h : ∀ t : Fin a' → I, HEq (p (t ∘ Fin.cast ha)) (p' t)) :
    X.naiveClass k hd he ⟦p⟧ = X.naiveClass k hd' he' ⟦p'⟧ := by
  subst ha hb
  rw [show p = p' from GenLoop.ext _ _ fun t => eq_of_heq (h t)]

end StableSign

open StableSign

/-- **Graded commutativity.** Let `p : Iᵈ → R_n` and `q : Iᵉ → R_m` be loops in a commutative ring
spectrum, and let `k = d - n` and `l = e - m`. The product `(-1)^(nl) [p · q] ∈ π_{k+l}R` of their
classes is `(-1)^(kl)` times the product `(-1)^(mk) [q · p]` in the other order. -/
theorem naiveClass_mulLoop_comm {R : OrthogonalRing} (hR : IsCommutativeRing R)
    {d e n m : ℕ} {k l : ℤ} (hk : (d : ℤ) = k + n) (hl : (e : ℤ) = l + m)
    (he : (-(k + l)).toNat + 2 ≤ n + m) (p : GenLoop (Fin d) (R.X n) (R.base n))
    (q : GenLoop (Fin e) (R.X m) (R.base m)) :
    (n * l).negOnePow • OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum (k + l)
        (by omega) he ⟦R.mulLoop p q⟧ =
      (k * l).negOnePow • (m * k).negOnePow • OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum
        (k + l) (by omega) (by omega) ⟦R.mulLoop q p⟧ := by
  have hd : ((d + e : ℕ) : ℤ) = k + l + (n + m : ℕ) := by omega
  have hd' : ((e + d : ℕ) : ℤ) = k + l + (m + n : ℕ) := by omega
  have he' : (-(k + l)).toNat + 2 ≤ m + n := by omega
  let r : GenLoop (Fin (d + e)) (R.X (n + m)) (R.base (n + m)) :=
    ⟨⟨fun t => R.μ m n (n + m) (Nat.add_comm m n) (q fun j => t (Fin.natAdd d j))
        (p fun i => t (Fin.castAdd e i)),
      R.continuous_mul _ (q.1.continuous.comp (continuous_pi fun j =>
        continuous_apply (Fin.natAdd d j))) (p.1.continuous.comp
          (continuous_pi fun i => continuous_apply (Fin.castAdd e i)))⟩,
    fun t ⟨i, hi⟩ => by
      induction i using Fin.addCases with
      | left i =>
        exact (congrArg (R.μ m n _ _ _ ·) (p.2 _ ⟨i, hi⟩)).trans
          (R.μ_base m n _ _ _ (R.base n)).2
      | right j =>
        exact (congrArg (R.μ m n _ _ · _) (q.2 _ ⟨j, hi⟩)).trans
          (R.μ_base m n _ _ (R.base m) _).1⟩
  let s (a b : ℕ) : Equiv.Perm (Fin (a + b)) := finAddFlip.trans (finCongr (Nat.add_comm b a))
  let r' : GenLoop (Fin (d + e)) (R.X (n + m)) (R.base (n + m)) :=
    ⟨⟨fun t => r (t ∘ s d e), r.1.continuous.comp (continuous_pi fun k =>
      continuous_apply (s d e k))⟩, fun t ⟨k, hk⟩ => r.2 _ ⟨(s d e).symm k, by simpa using hk⟩⟩
  have h1 := naiveClass_act_perm R.toMatrixGroupSpectrum (k + l) hd he (s n m)
    (OrthogonalSpectrum.blockSwap n m (n + m) rfl) rfl r (R.mulLoop p q) fun t =>
      hR n m (n + m) rfl (Nat.add_comm m n) _ _
  have h2 := naiveClass_comp_perm R.toMatrixGroupSpectrum (k + l) hd he (s d e) r r' fun _ => rfl
  have h3 : OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum (k + l) hd he ⟦r'⟧ =
      OrthogonalSpectrum.naiveClass R.toMatrixGroupSpectrum (k + l) hd' he' ⟦R.mulLoop q p⟧ := by
    refine naiveClass_congr (X := R.toMatrixGroupSpectrum) (Nat.add_comm d e) (Nat.add_comm n m)
      r' (R.mulLoop q p) fun t => ?_
    have e1 (j : Fin e) : Fin.cast (Nat.add_comm d e) (s d e (Fin.natAdd d j)) =
        Fin.castAdd d j :=
      finAddFlip_apply_natAdd j d
    have e2 (i : Fin d) : Fin.cast (Nat.add_comm d e) (s d e (Fin.castAdd e i)) =
        Fin.natAdd e i :=
      finAddFlip_apply_castAdd i e
    refine (heq_of_eq ?_).trans (mul_heq R (Nat.add_comm n m) (Nat.add_comm m n) rfl _ _)
    exact congrArg₂ (R.μ m n (n + m) _) (congrArg q (funext fun j => congrArg t (e1 j)))
      (congrArg p (funext fun i => congrArg t (e2 i)))
  have hs (a b : ℕ) : Equiv.Perm.sign (s a b) = ((a * b : ℕ) : ℤ).negOnePow :=
    (TopologicalWedge.sign_finAddFlip a b).trans (zpow_natCast _ _).symm
  rw [h1, ← h3, h2, hs, hs, smul_smul, smul_smul, smul_smul, ← Int.negOnePow_add,
    ← Int.negOnePow_add, ← Int.negOnePow_add]
  refine congrArg (· • _) ((Int.negOnePow_eq_iff _ _).2 ⟨-(k * l) - m * k, ?_⟩)
  push_cast
  rw [hk, hl]
  ring

end FurtherNotions
