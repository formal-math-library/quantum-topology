import Canon.Lemmas.NgDGA.StableTame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The cylinder of a map of semifree algebras

For a chain map `f` from the semifree algebra on `X` to that on `Y` the cylinder is the semifree
algebra on the generators `y`, `x` and `x̂` with `∂ x̂ = x - f x - K (∂ x)`, where `K` is the
homotopy with `K x = x̂`. The pairs `x̂`, `x` cancel, so the cylinder is stably equivalent to the
algebra on `Y`.

* `KnotContact.Windows.IsSemifree deg d`: the values `d` on the generators give a differential
  graded algebra.
* `KnotContact.Windows.cylinder deg d d' f`: the differential of the cylinder on the generators.
-/

noncomputable section

namespace KnotContact.Windows

open NgDGA

variable {R : Type*} [CommRing R] {X Y : Type*}

/-- The values `d` on generators of the degrees `deg` give a differential graded algebra: `d` lowers
degrees by one and squares to zero. -/
structure IsSemifree (deg : X → ℕ) (d : X → FreeAlgebra R X) : Prop where
  mem_homog : ∀ x, d x ∈ homog R deg (deg x - 1)
  eq_zero : ∀ x, deg x = 0 → d x = 0
  signedDer_eq_zero : ∀ x, signedDer deg d (d x) = 0

/-- The homotopy of the cylinder of `f`: it sends a generator `x` to `x̂`, and a product `a b` to
`± a K b + K a f b`. -/
def cylinderHom (deg : X → ℕ) (f : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R (Y ⊕ (X ⊕ X)) :=
  twistedDer ((rename R (Sum.inr ∘ Sum.inr)).comp (parity R deg)) ((rename R Sum.inl).comp f)
    fun x => FreeAlgebra.ι R (Sum.inr (Sum.inl x))

/-- The cylinder of `f`: the generators `y` and `x` with their differentials, and `x̂` with
`∂ x̂ = x - f x - K (∂ x)`. -/
def cylinder (deg : X → ℕ) (d : X → FreeAlgebra R X) (d' : Y → FreeAlgebra R Y)
    (f : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) : Y ⊕ (X ⊕ X) → FreeAlgebra R (Y ⊕ (X ⊕ X))
  | .inl y => rename R Sum.inl (d' y)
  | .inr (.inl x) => FreeAlgebra.ι R (Sum.inr (Sum.inr x)) -
      rename R Sum.inl (f (FreeAlgebra.ι R x)) - cylinderHom deg f (d x)
  | .inr (.inr x) => rename R (Sum.inr ∘ Sum.inr) (d x)

variable {deg : X → ℕ} {d : X → FreeAlgebra R X} {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y}

/-- The parity of the differential of a generator. -/
theorem IsSemifree.parity_eq (h : IsSemifree deg d) (x : X) :
    parity R deg (d x) = -((-1 : R) ^ deg x • d x) := by
  rw [parity_of_mem_homog (h.mem_homog x)]
  rcases hx : deg x with _ | m
  · simp [h.eq_zero x hx]
  · simp [pow_succ]

/-- The differential of a semifree algebra squares to zero. -/
theorem IsSemifree.signedDer_signedDer (h : IsSemifree deg d) (p : FreeAlgebra R X) :
    signedDer deg d (signedDer deg d p) = 0 :=
  NgDGA.signedDer_signedDer h.parity_eq h.signedDer_eq_zero p

theorem rename_inr_mem_homog {m : ℕ} {p : FreeAlgebra R X} (hp : p ∈ homog R deg m) :
    rename R (Sum.inr ∘ Sum.inr) p ∈ homog R (stabDeg deg' deg) m :=
  rename_mem_homog (fun _ => rfl) hp

theorem rename_inl_mem_homog {m : ℕ} {p : FreeAlgebra R Y} (hp : p ∈ homog R deg' m) :
    rename R Sum.inl p ∈ homog R (stabDeg deg' deg) m :=
  rename_mem_homog (fun _ => rfl) hp

variable {f : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}

/-- The homotopy of the cylinder raises degrees by one. -/
theorem cylinderHom_mem_homog (hf : ∀ x, f (FreeAlgebra.ι R x) ∈ homog R deg' (deg x)) {m : ℕ}
    {p : FreeAlgebra R X} (hp : p ∈ homog R deg m) :
    cylinderHom deg f p ∈ homog R (stabDeg deg' deg) (m + 1) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction u with
    | nil => simp [cylinderHom]
    | cons a l ih =>
      have hw : (l.map (FreeAlgebra.ι R)).prod ∈ homog R deg (l.map deg).sum :=
        Submodule.subset_span ⟨l, rfl, rfl⟩
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [cylinderHom, twistedDer_mul, ← cylinderHom]
      refine add_mem ?_ ?_
      · simp only [AlgHom.comp_apply, parity_ι, map_smul, smul_mul_assoc]
        rw [add_assoc]
        exact Submodule.smul_mem _ _ (mul_mem_homog (rename_inr_mem_homog (ι_mem_homog deg a)) ih)
      · have h1 : cylinderHom deg f (FreeAlgebra.ι R a) ∈
            homog R (stabDeg deg' deg) (deg a + 1) := by
          rw [cylinderHom, twistedDer_ι]
          exact ι_mem_homog (R := R) (stabDeg deg' deg) (Sum.inr (Sum.inl a) : Y ⊕ (X ⊕ X))
        have h2 := mul_mem_homog h1 (rename_inl_mem_homog (deg := deg) (map_mem_homog hf hw))
        rwa [add_right_comm] at h2
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- The homotopy of the cylinder on a product. -/
theorem cylinderHom_mul (p q : FreeAlgebra R X) : cylinderHom deg f (p * q) =
    rename R (Sum.inr ∘ Sum.inr) (parity R deg p) * cylinderHom deg f q +
      cylinderHom deg f p * rename R Sum.inl (f q) :=
  twistedDer_mul ..

/-- The parity automorphism and a map that keeps degrees commute. -/
theorem parity_map (hf : ∀ x, f (FreeAlgebra.ι R x) ∈ homog R deg' (deg x)) (p : FreeAlgebra R X) :
    parity R deg' (f p) = f (parity R deg p) := by
  have : (parity R deg').comp f = f.comp (parity R deg) := by
    ext x
    simp [parity_of_mem_homog (hf x)]
  exact DFunLike.congr_fun this p

/-- The homotopy of the cylinder is odd. -/
theorem parity_cylinderHom (hf : ∀ x, f (FreeAlgebra.ι R x) ∈ homog R deg' (deg x))
    (p : FreeAlgebra R X) :
    parity R (stabDeg deg' deg) (cylinderHom deg f p) = -cylinderHom deg f (parity R deg p) := by
  have hr : ∀ q : FreeAlgebra R X, parity R (stabDeg deg' deg) (rename R (Sum.inr ∘ Sum.inr) q) =
      rename R (Sum.inr ∘ Sum.inr) (parity R deg q) :=
    parity_map fun x => rename_inr_mem_homog (ι_mem_homog deg x)
  have hl : ∀ q : FreeAlgebra R Y, parity R (stabDeg deg' deg) (rename R Sum.inl q) =
      rename R Sum.inl (parity R deg' q) :=
    parity_map fun y => rename_inl_mem_homog (ι_mem_homog deg' y)
  induction p using FreeAlgebra.induction with
  | grade0 r => simp [cylinderHom]
  | grade1 x => simp [cylinderHom, stabDeg, pow_succ]
  | mul a b ha hb =>
    rw [cylinderHom_mul, map_add, map_mul, map_mul, ha, hb, hr, hl, parity_map hf, map_mul,
      cylinderHom_mul]
    noncomm_ring
  | add a b ha hb => simp [ha, hb]; abel

variable (hd : IsSemifree deg d) (hd' : IsSemifree deg' d')
  (hf : ∀ x, f (FreeAlgebra.ι R x) ∈ homog R deg' (deg x))
  (hfd : ∀ x, f (d x) = signedDer deg' d' (f (FreeAlgebra.ι R x)))

include hd hf hfd in
/-- The homotopy of the cylinder joins the identity and `f`. -/
theorem signedDer_cylinderHom (p : FreeAlgebra R X) :
    signedDer (stabDeg deg' deg) (cylinder deg d d' f) (cylinderHom deg f p) +
        cylinderHom deg f (signedDer deg d p) =
      rename R (Sum.inr ∘ Sum.inr) p - rename R Sum.inl (f p) := by
  have hr : ∀ q : FreeAlgebra R X, signedDer (stabDeg deg' deg) (cylinder deg d d' f)
      (rename R (Sum.inr ∘ Sum.inr) q) = rename R (Sum.inr ∘ Sum.inr) (signedDer deg d q) :=
    intertwine (fun x => rename_inr_mem_homog (ι_mem_homog deg x)) fun x => by simp [cylinder]
  have hl : ∀ q : FreeAlgebra R Y, signedDer (stabDeg deg' deg) (cylinder deg d d' f)
      (rename R Sum.inl q) = rename R Sum.inl (signedDer deg' d' q) :=
    intertwine (fun y => rename_inl_mem_homog (ι_mem_homog deg' y)) fun y => by simp [cylinder]
  have hfd' : ∀ q, signedDer deg' d' (f q) = f (signedDer deg d q) :=
    intertwine hf fun x => (hfd x).symm
  have hp : ∀ q, parity R deg (parity R deg q) = q := fun q =>
    DFunLike.congr_fun (parity_comp_parity deg) q
  induction p using FreeAlgebra.induction with
  | grade0 r => simp [cylinderHom]
  | grade1 x => simp [cylinderHom, cylinder]
  | mul a b ha hb =>
    rw [cylinderHom_mul, map_add, signedDer_mul, signedDer_mul, signedDer_mul, map_add,
      cylinderHom_mul, cylinderHom_mul, hr, hl, hfd', parity_cylinderHom hf,
      parity_map fun x => rename_inr_mem_homog (deg' := deg') (ι_mem_homog deg x), hp,
      signedDer_parity hd.parity_eq, map_neg, map_mul, map_mul, map_mul]
    linear_combination (norm := noncomm_ring)
      congrArg (fun x => rename R (Sum.inr ∘ Sum.inr) a * x) hb +
      congrArg (fun x => x * rename R Sum.inl (f b)) ha
  | add a b ha hb =>
    simp only [map_add]
    linear_combination (norm := abel) ha + hb

include hd hd' hf hfd in
/-- The cylinder is a semifree algebra. -/
theorem isSemifree_cylinder : IsSemifree (stabDeg deg' deg) (cylinder deg d d' f) where
  mem_homog x := by
    rcases x with y | x | x
    · exact rename_inl_mem_homog (hd'.mem_homog y)
    · refine sub_mem (sub_mem (ι_mem_homog (R := R) (stabDeg deg' deg)
        (Sum.inr (Sum.inr x) : Y ⊕ (X ⊕ X))) (rename_inl_mem_homog (hf x))) ?_
      rcases hx : deg x with _ | m
      · simp [hd.eq_zero x hx]
      · have h := cylinderHom_mem_homog (deg' := deg') hf (hd.mem_homog x)
        rw [hx] at h
        simpa [stabDeg, hx] using h
    · exact rename_inr_mem_homog (hd.mem_homog x)
  eq_zero x hx := by
    rcases x with y | x | x
    · simp [cylinder, hd'.eq_zero y hx]
    · simp [stabDeg] at hx
    · simp [cylinder, hd.eq_zero x hx]
  signedDer_eq_zero x := by
    have hr : ∀ q : FreeAlgebra R X, signedDer (stabDeg deg' deg) (cylinder deg d d' f)
        (rename R (Sum.inr ∘ Sum.inr) q) = rename R (Sum.inr ∘ Sum.inr) (signedDer deg d q) :=
      intertwine (fun x => rename_inr_mem_homog (ι_mem_homog deg x)) fun x => by simp [cylinder]
    have hl : ∀ q : FreeAlgebra R Y, signedDer (stabDeg deg' deg) (cylinder deg d d' f)
        (rename R Sum.inl q) = rename R Sum.inl (signedDer deg' d' q) :=
      intertwine (fun y => rename_inl_mem_homog (ι_mem_homog deg' y)) fun y => by simp [cylinder]
    rcases x with y | x | x
    · exact (hl _).trans (by rw [hd'.signedDer_eq_zero, map_zero])
    · have h := signedDer_cylinderHom hd hf hfd (d' := d') (d x)
      rw [hd.signedDer_eq_zero, map_zero, add_zero] at h
      simp only [cylinder, map_sub, signedDer_ι, h, hl, ← hfd]
      abel
    · exact (hr _).trans (by rw [hd.signedDer_eq_zero, map_zero])

/-- The letters of the homotopy: if `f` sends the generators in `s` to terms in the generators in
`t`, then `K p`, for `p` in the generators `s`, is a term in the `y` in `t` and the `x` and `x̂`
with `x` in `s`. -/
theorem cylinderHom_mem_adjoin {s : Set X} {t : Set Y} {T : Set (Y ⊕ (X ⊕ X))}
    (hst : ∀ x ∈ s, f (FreeAlgebra.ι R x) ∈ Algebra.adjoin R (FreeAlgebra.ι R '' t))
    (ht : ∀ y ∈ t, .inl y ∈ T) (hs : ∀ x ∈ s, .inr (.inl x) ∈ T ∧ .inr (.inr x) ∈ T)
    {p : FreeAlgebra R X} (hp : p ∈ Algebra.adjoin R (FreeAlgebra.ι R '' s)) :
    cylinderHom deg f p ∈ Algebra.adjoin R (FreeAlgebra.ι R '' T) := by
  have hl : Algebra.adjoin R (FreeAlgebra.ι R '' s) ≤
      (Algebra.adjoin R (FreeAlgebra.ι R '' t)).comap f := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hst x hx
  have hr : Algebra.adjoin R (FreeAlgebra.ι R '' s) ≤
      (Algebra.adjoin R (FreeAlgebra.ι R '' s)).comap (parity R deg) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa using Subalgebra.smul_mem _ (Algebra.subset_adjoin
      (Set.mem_image_of_mem (FreeAlgebra.ι R) hx)) ((-1 : R) ^ deg x)
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [cylinderHom, twistedDer_ι]
    exact Algebra.subset_adjoin ⟨_, (hs x hx).1, rfl⟩
  | algebraMap r => simp [cylinderHom]
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb =>
    rw [cylinderHom_mul]
    exact add_mem (mul_mem (rename_mem_adjoin (fun x hx => (hs x hx).2) (hr ha')) hb)
      (mul_mem ha (rename_mem_adjoin ht (hl hb')))

include hd hd' hf hfd in
/-- The pairs `x̂`, `x` cancel: the cylinder of `f` is stably equivalent to the target of `f`. -/
theorem stableEquiv_cylinder [Finite X] [Finite Y] :
    StableEquiv (stabDeg deg' deg) (cylinder deg d d' f) deg' d' := by
  have hM := isSemifree_cylinder hd hd' hf hfd
  let π : FreeAlgebra R (Y ⊕ (X ⊕ X)) →ₐ[R] FreeAlgebra R Y :=
    FreeAlgebra.lift R (Sum.elim (FreeAlgebra.ι R)
      (Sum.elim (fun _ => 0) fun x => f (FreeAlgebra.ι R x)))
  have hl : ∀ q, π (rename R Sum.inl q) = q := fun q => by
    have : π.comp (rename R Sum.inl) = AlgHom.id R _ := by ext y; simp [π]
    exact DFunLike.congr_fun this q
  have hr : ∀ q, π (rename R (Sum.inr ∘ Sum.inr) q) = f q := fun q => by
    have : π.comp (rename R (Sum.inr ∘ Sum.inr)) = f := by ext y; simp [π]
    exact DFunLike.congr_fun this q
  have hK : ∀ q, π (cylinderHom deg f q) = 0 := by
    intro q
    induction q using FreeAlgebra.induction with
    | grade0 r => simp [cylinderHom]
    | grade1 x => simp [cylinderHom, π]
    | mul a b ha hb => rw [cylinderHom_mul, map_add, map_mul, map_mul, ha, hb]; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  suffices h : ∃ F ∈ tame R (stabDeg deg' deg),
      ∀ x, signedDer (stabDeg deg' deg) (cylinder deg d d' f) (F x) =
        F (signedDer (stabDeg deg' deg) (stabGen d') x) by
    obtain ⟨F, hF, h⟩ := h
    exact .of_chainEquiv_stab (.of_tame hF h)
  refine exists_tame_chain_of_cancellation (π := π) hM.mem_homog hM.signedDer_eq_zero hM.eq_zero
    hd'.mem_homog hd'.signedDer_eq_zero hd'.eq_zero (fun x => ?_) (fun x => ?_)
    (fun x => by simp [π]) 1 (one_mem _) (fun y => by simp [π]) deg (fun _ => 1) fun x => ?_
  · rcases x with y | x | x
    · simpa [π, stabDeg] using ι_mem_homog deg' y
    · simp [π]
    · simpa [π, stabDeg] using hf x
  · rcases x with y | x | x
    · simp [cylinder, hl, π]
    · simp [cylinder, hl, hK, π]
    · simp [cylinder, hr, hfd, π]
  · have hx : cylinderHom deg f (d x) ∈ Algebra.adjoin R (FreeAlgebra.ι R '' {z : Y ⊕ (X ⊕ X) |
        ∀ r, z = .inr (.inr r) → deg r < deg x}) := by
      rcases Nat.eq_zero_or_pos (deg x) with h0 | h0
      · simp [hd.eq_zero x h0]
      · exact cylinderHom_mem_adjoin (t := Set.univ)
          (fun _ _ => by simp [FreeAlgebra.adjoin_range_ι]) (fun _ _ => by simp)
          (fun z hz => by simp only [Set.mem_ofPred_eq] at hz; simp; omega)
          (mem_adjoin_of_mem_homog (hd.mem_homog x))
    have hy : rename R Sum.inl (f (FreeAlgebra.ι R x)) ∈ Algebra.adjoin R (FreeAlgebra.ι R ''
        {z : Y ⊕ (X ⊕ X) | ∀ r, z = .inr (.inr r) → deg r < deg x}) :=
      rename_mem_adjoin (s := Set.univ) (fun y _ => by simp)
        (by simp [FreeAlgebra.adjoin_range_ι])
    have e : cylinder deg d d' f (.inr (.inl x)) -
        ((1 : Rˣ) : R) • FreeAlgebra.ι R (Sum.inr (Sum.inr x)) =
          -rename R Sum.inl (f (FreeAlgebra.ι R x)) - cylinderHom deg f (d x) := by
      simp only [cylinder, Units.val_one, one_smul]
      abel
    rw [e]
    exact sub_mem (neg_mem hy) hx

end KnotContact.Windows
