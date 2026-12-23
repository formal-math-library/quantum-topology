import Canon.Lemmas.LieSuper.Duflo.DufloMap
import Canon.Lemmas.LieSuper.Duflo.AdjointCoproduct
import Canon.Lemmas.KashiwaraVergne.Tder
import Canon.LieSuper.HomogeneousBasis

/-!
# Tangential derivations on the invariants of `S(g × g)`: integration by parts

Let `g` be a Lie superalgebra on a finite-dimensional space `L` and `u = (u₀, u₁)` a tangential
derivation of the free Lie algebra in two letters.  On the invariants of `S(g × g)` the
coderivation `D_u = tanCoder g u` is the cap product with minus the value `τ (div u)` of the
divergence of `u` (`tanCoder_apply_of_mem_symmetricInvariants`).  The evaluation `τ` of cyclic
words sends the Jacobian cocycle of `u` to `jacOf` of `D_u` and `-τ (div u)` (`trEval_jac`), and
it intertwines the tangential automorphism `exp u` with the coalgebra map `tanAut g u`
(`trEval_tanExp`).

The steps: the adjoint representation `adRep g` of `U(g)` carries the values of noncommutative
series at `X₀`, `X₁` to their values at `ad ∘ x₀`, `ad ∘ x₁`; the twisted derivative
`adTwist g i f` of a map `f : S(g × g) → L` along the `i`-th factor, whose supertrace on a Lie
series `Φ` is the value of `x_i ∂_i Φ` (Alekseev–Torossian, Remark 5.2); the integration by
parts against an invariant, which uses the supertrace over a homogeneous basis of `g`.
-/

namespace LieSuper

open scoped TensorProduct

open UniversalEnveloping

namespace Duflo

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-! ### The adjoint representation of `U(g)` and transfer from `U(g)` to `End g` -/

section AdRep

/-- A ring map sends the iterated commutator along a word to the iterated commutator of the
images. -/
theorem map_commWord {Y R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (N : Y → R) (w : List Y) :
    φ (KV.commWord N w) = KV.commWord (fun y => φ (N y)) w := by
  cases w with
  | nil => simp [KV.commWord]
  | cons y w =>
    induction w using List.reverseRecOn with
    | nil => simp [KV.commWord]
    | append_singleton w z ih =>
      simp only [KV.commWord, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      rw [map_sub, map_mul, map_mul, ih]

omit [CharZero k] in
/-- The adjoint maps satisfy the defining relation of `U(g)` in `End g`: the super Jacobi
identity. -/
theorem bracket_mul_bracket {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    (g.bracket x * g.bracket y : Module.End k L) =
      (-1 : k) ^ (i.val * j.val) • (g.bracket y * g.bracket x) + g.bracket (g.bracket x y) := by
  refine linearMap_ext_of_parts g.part g.isCompl fun a z hz => ?_
  have hJ := g.jacobi i j a x y z hx hy hz
  rw [g.bracket_skew a (i + j) z (g.bracket x y) hz (g.bracket_mem i j x y hx hy),
    g.bracket_skew a i z x hz hx] at hJ
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one a with rfl | rfl <;>
    simp only [ZMod.val_zero, ZMod.val_one, h11, add_zero, zero_add, mul_zero, mul_one,
      pow_zero, pow_one, one_smul, neg_smul, map_neg, neg_neg] at hJ ⊢ <;>
    first
      | (rw [← sub_eq_zero, ← hJ]; abel1)
      | (rw [← sub_eq_zero, ← neg_eq_zero, ← hJ]; abel1)

/-- The adjoint representation `U(g) → End g`, the algebra map extending `x ↦ [x, ·]`. -/
noncomputable def adRep : UniversalEnveloping g →ₐ[k] Module.End k L :=
  UniversalEnveloping.lift (g := g) g.bracket (by
    intro i j x y hx hy
    exact bracket_mul_bracket g hx hy)

omit [CharZero k] in
/-- The adjoint representation on an element of `g` is its adjoint map. -/
theorem adRep_ι (x : L) : adRep g (UniversalEnveloping.ι g x) = g.bracket x :=
  UniversalEnveloping.lift_ι _ _ x

omit [CharZero k] in
/-- The adjoint representation restricts to the adjoint maps on `g`. -/
theorem adRep_comp_ι : (adRep g).toLinearMap ∘ₗ UniversalEnveloping.ι g = g.bracket :=
  LinearMap.ext fun x => adRep_ι g x

omit [CharZero k] in
/-- The adjoint representation sends the maps `X`, `Y` to the maps `ad ∘ x₀`, `ad ∘ x₁`. -/
theorem adRep_comp_genU (i : Fin 2) :
    (adRep g).toLinearMap ∘ₗ genU g i = genEnd g i := by
  rw [genU, genEnd, ← LinearMap.comp_assoc, adRep_comp_ι]

omit [CharZero k] in
/-- Values at `ad ∘ x_i` are the adjoint representation of the values at `X`, `Y`. -/
theorem ev_genEnd (Φ : KV.Ass k (Fin 2)) :
    (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) Φ).ofConv =
      (adRep g).toLinearMap ∘ₗ
        (ev (ab (double g)) (ab_bracket (double g)) (genU g) Φ).ofConv := by
  rw [algHom_comp_ev]
  congr 3
  exact funext fun i => (adRep_comp_genU g i).symm

/-- `ad` of an iterated convolution bracket of the coordinates is the value of the iterated
commutator of the letters. -/
theorem bracket_comp_brWord (w : List (Fin 2)) :
    g.bracket ∘ₗ brWord g (ab (double g)) (lieGen (ab (double g)) (ab_bracket (double g)) coord) w =
      (ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
        (KV.commWord KV.Ass.gen w)).ofConv := by
  have h1 := ι_comp_brWord (g := g) (h := ab (double g))
    (lieGen_mem_evenMaps (hs := ab_bracket (double g)) (coord_mem_part g)) w
  have h2 : KV.commWord (fun y => WithConv.toConv (UniversalEnveloping.ι g ∘ₗ
        lieGen (ab (double g)) (ab_bracket (double g)) coord y)) w =
      ev (ab (double g)) (ab_bracket (double g)) (genU g) (KV.commWord KV.Ass.gen w) := by
    rw [map_commWord]
    congr 1
    exact funext fun y => (ev_gen (genU g) y).symm
  rw [ev_genEnd, ← h2, ← h1, ← LinearMap.comp_assoc, adRep_comp_ι]

/-- Values at `ad ∘ x₀`, `ad ∘ x₁` turn a tangential derivation into the precomposition with
its coderivation. -/
theorem ev_genEnd_tupleDer {u : Fin 2 → KV.Ass k (Fin 2)} (hu : ∀ i, u i ∈ KV.lie k (Fin 2))
    (Φ : KV.Ass k (Fin 2)) :
    (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) (KV.tupleDer u Φ)).ofConv =
      (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) Φ).ofConv ∘ₗ tanCoder g u := by
  have h := ev_algHom_tupleDer (adRep g) hu Φ
  rwa [show (fun i => (adRep g).toLinearMap ∘ₗ genU g i) = genEnd g from
    funext (adRep_comp_genU g)] at h

/-- Values at `ad ∘ x₀`, `ad ∘ x₁` turn a tangential automorphism into the precomposition with
its coalgebra map. -/
theorem ev_genEnd_tanExp {u : Fin 2 → KV.Ass k (Fin 2)} (hu : ∀ i, u i ∈ KV.lie k (Fin 2))
    (Φ : KV.Ass k (Fin 2)) :
    (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) (KV.tanExp u Φ)).ofConv =
      (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) Φ).ofConv ∘ₗ tanAut g u := by
  have h := ev_algHom_tanExp (adRep g) hu Φ
  rwa [show (fun i => (adRep g).toLinearMap ∘ₗ genU g i) = genEnd g from
    funext (adRep_comp_genU g)] at h

omit [CharZero k] in
/-- The value of `trEvalLin` at a series: the supertrace of the value of the series minus its
constant term. -/
theorem trEvalLin_apply (Φ : KV.Ass k (Fin 2)) :
    trEvalLin g Φ = g.supertrace ∘ₗ (ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
      (Φ - algebraMap k _ (KV.Ass.coeff [] Φ))).ofConv :=
  rfl

end AdRep

/-! ### The twisted derivative `Θ̃ⁱ_f` of an `L`-valued map along the `i`-th factor -/

section AdTwist

omit [CharZero k] in
/-- The product of two powers of the parity automorphism with exponents read in `ZMod 2`. -/
theorem parityHom_pow_val_mul_pow_val {W : Type*} [AddCommGroup W] [Module k W]
    (s : LieSuperalgebraB k W) (p j : ZMod 2) :
    (parityHom s).toLinearMap ^ p.val * (parityHom s).toLinearMap ^ j.val =
      (parityHom s).toLinearMap ^ (p + j).val := by
  have hsign : ∀ p j i : ZMod 2,
      (j.val * i.val + p.val * i.val) % 2 = ((p + j).val * i.val) % 2 := by decide
  ext c
  induction c using DirectSum.Decomposition.inductionOn (part s) with
  | zero => simp only [map_zero]
  | @homogeneous i c =>
    rw [Module.End.mul_apply, parityHom_pow_of_mem c.2, map_smul, parityHom_pow_of_mem c.2,
      parityHom_pow_of_mem c.2, smul_smul, ← pow_add, neg_one_pow_eq_pow_mod_two, hsign,
      ← neg_one_pow_eq_pow_mod_two]
  | add c d hc hd => rw [map_add, map_add, hc, hd]

/-- The adjoint action on `S(g × g)` of the `i`-th factor, linear in the element of `g`. -/
noncomputable def adFactor (i : Fin 2) : L →ₗ[k] Module.End k (Sym₂ g) :=
  adjointActionₗ (double g) ∘ₗ LinearMap.single k (fun _ : Fin 2 => L) i

/-- The projection of `g` onto its part of degree `0` (`evenProj`) or `1` (`oddProj`). -/
noncomputable def evenProj : Module.End k L :=
  (g.part 0).projection (g.part 1) g.isCompl

/-- The projection of `g` onto its odd part. -/
noncomputable def oddProj : Module.End k L :=
  (g.part 1).projection (g.part 0) g.isCompl.symm

/-- The twisted derivative `Θ̃ⁱ_f : S(g × g) → End g` of a map `f : S(g × g) → g` along the
`i`-th factor: `Θ̃ⁱ_f (c) (z) = f (adⁱ_z c)` for even `z` and `f (adⁱ_z (Π c))` for odd `z`,
where `Π` is the parity automorphism.  For an even `f` it is an even map, and the supertrace of
`Θ̃ⁱ_f (c)` is the supertrace of `z ↦ f (adⁱ_z c)`. -/
noncomputable def adTwist (i : Fin 2) (f : Sym₂ g →ₗ[k] L) : Sym₂ g →ₗ[k] Module.End k L :=
  LinearMap.mk₂ k
    (fun c z => f (adFactor g i (evenProj g z) c) +
      f (adFactor g i (oddProj g z) (parityHom (ab (double g)) c)))
    (fun c c' z => by simp only [map_add]; abel)
    (fun r c z => by simp only [map_smul, smul_add])
    (fun c z z' => by simp only [map_add, LinearMap.add_apply]; abel)
    (fun r c z => by simp only [map_smul, LinearMap.smul_apply, smul_add])

/-- The value of `Θ̃ⁱ_f (c)` at an even `z` is `f (adⁱ_z c)`. -/
theorem adTwist_apply_of_mem_zero (i : Fin 2) (f : Sym₂ g →ₗ[k] L) (c : Sym₂ g) {z : L}
    (hz : z ∈ g.part 0) : adTwist g i f c z = f (adFactor g i z c) := by
  have h0 : evenProj g z = z := Submodule.projection_apply_of_mem_left g.isCompl hz
  have h1 : oddProj g z = 0 := (Submodule.projection_apply_eq_zero_iff g.isCompl.symm).2 hz
  rw [adTwist, LinearMap.mk₂_apply, h0, h1, map_zero, LinearMap.zero_apply, map_zero, add_zero]

/-- The value of `Θ̃ⁱ_f (c)` at an odd `z` is `f (adⁱ_z (Π c))`, with the parity automorphism
`Π`. -/
theorem adTwist_apply_of_mem_one (i : Fin 2) (f : Sym₂ g →ₗ[k] L) (c : Sym₂ g) {z : L}
    (hz : z ∈ g.part 1) :
    adTwist g i f c z = f (adFactor g i z (parityHom (ab (double g)) c)) := by
  have h0 : evenProj g z = 0 := (Submodule.projection_apply_eq_zero_iff g.isCompl).2 hz
  have h1 : oddProj g z = z := Submodule.projection_apply_of_mem_left g.isCompl.symm hz
  rw [adTwist, LinearMap.mk₂_apply, h0, h1, map_zero, LinearMap.zero_apply, map_zero, zero_add]

/-- `Θ̃ⁱ_f (c) (z) = f (adⁱ_z (Π^p c))` for `z` of degree `p`. -/
theorem adTwist_apply_of_mem (i : Fin 2) (f : Sym₂ g →ₗ[k] L) (c : Sym₂ g) {p : ZMod 2} {z : L}
    (hz : z ∈ g.part p) :
    adTwist g i f c z =
      f (adFactor g i z (((parityHom (ab (double g))).toLinearMap ^ p.val) c)) := by
  have key : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
  rcases key p with rfl | rfl
  · rw [adTwist_apply_of_mem_zero g i f c hz, ZMod.val_zero, pow_zero]
    rfl
  · rw [adTwist_apply_of_mem_one g i f c hz, ZMod.val_one, pow_one]
    rfl

/-- The value of `Θ̃ⁱ_f (c)` at any `z`, through the even and the odd part of `z`. -/
theorem adTwist_apply (i : Fin 2) (f : Sym₂ g →ₗ[k] L) (c : Sym₂ g) (z : L) :
    adTwist g i f c z = f (adFactor g i (evenProj g z) c) +
      f (adFactor g i (oddProj g z) (parityHom (ab (double g)) c)) :=
  rfl

omit [CharZero k] in
/-- The bracket of `g × g` with an element of one factor on the left lies in that factor. -/
theorem double_bracket_single_left (i : Fin 2) (w : L) (v : Fin 2 → L) :
    (double g).bracket ((LinearMap.single k (fun _ : Fin 2 => L) i) w) v =
      (LinearMap.single k (fun _ : Fin 2 => L) i) (g.bracket w (v i)) := by
  funext l
  change g.bracket ((Pi.single i w : Fin 2 → L) l) (v l) =
    (Pi.single i (g.bracket w (v i)) : Fin 2 → L) l
  by_cases h : l = i
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- The adjoint action of the `i`-th factor preserves the degree. -/
theorem degreeComp_adFactor (i : Fin 2) (w : L) (n : ℕ) (d : Sym₂ g) :
    degreeComp (ab (double g)) (ab_bracket (double g)) n (adFactor g i w d) =
      adFactor g i w (degreeComp (ab (double g)) (ab_bracket (double g)) n d) :=
  degreeComp_adjointAction (double g) _ n d

/-- The twisted derivative `Θ̃ⁱ` is additive in the map. -/
theorem adTwist_add (i : Fin 2) (f f' : Sym₂ g →ₗ[k] L) :
    adTwist g i (f + f') = adTwist g i f + adTwist g i f' := by
  refine LinearMap.ext fun c => LinearMap.ext fun z => ?_
  simp only [adTwist_apply, LinearMap.add_apply]
  abel

/-- The twisted derivative `Θ̃ⁱ` is homogeneous in the map. -/
theorem adTwist_smul (i : Fin 2) (r : k) (f : Sym₂ g →ₗ[k] L) :
    adTwist g i (r • f) = r • adTwist g i f := by
  refine LinearMap.ext fun c => LinearMap.ext fun z => ?_
  simp only [adTwist_apply, LinearMap.smul_apply, smul_add]

/-- `Θ̃` respects the degree. -/
theorem adTwist_comp_degreeComp (i : Fin 2) (f : Sym₂ g →ₗ[k] L) (n : ℕ) :
    adTwist g i (f ∘ₗ degreeComp (ab (double g)) (ab_bracket (double g)) n) =
      adTwist g i f ∘ₗ degreeComp (ab (double g)) (ab_bracket (double g)) n := by
  refine LinearMap.ext fun c => LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, adTwist_apply, adTwist_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, degreeComp_adFactor, degreeComp_adFactor, degreeComp_parityHom]

/-- Base case: `Θ̃ⁱ` of the coordinate `x_j` is `-ad ∘ x_i` for `j = i` and zero otherwise. -/
theorem adTwist_lieGen (i j : Fin 2) :
    adTwist g i (lieGen (ab (double g)) (ab_bracket (double g)) coord j) =
      if j = i then -(g.bracket ∘ₗ lieGen (ab (double g)) (ab_bracket (double g)) coord i)
      else 0 := by
  have hom : ∀ (p : ZMod 2) (z : L), z ∈ g.part p → ∀ (q : ZMod 2) (c : Sym₂ g),
      c ∈ part (ab (double g)) q →
      adTwist g i (lieGen (ab (double g)) (ab_bracket (double g)) coord j) c z =
        (if j = i then -(g.bracket ∘ₗ lieGen (ab (double g)) (ab_bracket (double g)) coord i)
          else 0 : Sym₂ g →ₗ[k] Module.End k L) c z := by
    intro p z hz q c hc
    have hy : coord (k := k) i (linearPart (ab (double g)) (ab_bracket (double g)) c) ∈
        g.part q :=
      coord_mem_part g i q _ (linearPart_mem_part (ab_bracket (double g)) hc)
    have e1 : lieGen (ab (double g)) (ab_bracket (double g)) coord j (adFactor g i z c) =
        if j = i then
          g.bracket z (coord (k := k) i (linearPart (ab (double g)) (ab_bracket (double g)) c))
        else 0 := by
      have e0 : linearPart (ab (double g)) (ab_bracket (double g)) (adFactor g i z c) =
          (LinearMap.single k (fun _ : Fin 2 => L) i) (g.bracket z
            (linearPart (ab (double g)) (ab_bracket (double g)) c i)) :=
        (linearPart_adjointAction' (double g) _ c).trans (double_bracket_single_left g i z _)
      rw [lieGen, LinearMap.comp_apply, e0]
      by_cases h : j = i
      · subst h
        simp
      · rw [if_neg h]
        simp [Pi.single_eq_of_ne h]
    rw [adTwist_apply_of_mem g i _ c hz, parityHom_pow_of_mem hc, map_smul, map_smul, e1]
    split_ifs with h
    · rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        g.bracket_skew p q z _ hz hy, smul_neg, smul_smul, ← mul_pow, neg_mul_neg, one_mul,
        one_pow, one_smul]
      rfl
    · rw [smul_zero]
      rfl
  refine LinearMap.ext fun c => LinearMap.ext fun z => ?_
  induction c using induction_of_mem_part with
  | mem q c hc =>
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem (g := g) z
    rw [map_add, map_add, hom 0 a ha q c hc, hom 1 b hb q c hc]
  | add c c' h h' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h, h']

/-- Recursion: `Θ̃ⁱ_{[f, f']} = (ad ∘ f) * Θ̃ⁱ_{f'} - (ad ∘ f') * Θ̃ⁱ_f` for even `f`, `f'`. -/
theorem adTwist_convBracket (i : Fin 2) {f f' : Sym₂ g →ₗ[k] L}
    (hf : f ∈ evenMaps g (ab (double g))) (hf' : f' ∈ evenMaps g (ab (double g))) :
    adTwist g i (convBracket g (ab (double g)) f f') =
      convolve (ab (double g)) (g.bracket ∘ₗ f) (adTwist g i f') -
        convolve (ab (double g)) (g.bracket ∘ₗ f') (adTwist g i f) := by
  have hom : ∀ (p : ZMod 2) (z : L), z ∈ g.part p → ∀ c : Sym₂ g,
      adTwist g i (convBracket g (ab (double g)) f f') c z =
        (convolve (ab (double g)) (g.bracket ∘ₗ f) (adTwist g i f') -
          convolve (ab (double g)) (g.bracket ∘ₗ f') (adTwist g i f)) c z := by
    intro p z hz c
    have hA : (LinearMap.single k (fun _ : Fin 2 => L) i) z ∈ (double g).part p :=
      single_mem_part g i hz
    obtain ⟨A, hAdef⟩ : ∃ A : Module.End k (Sym₂ g), A = adFactor g i z := ⟨_, rfl⟩
    obtain ⟨P, hPdef⟩ : ∃ P : Module.End k (Sym₂ g),
      P = (parityHom (ab (double g))).toLinearMap ^ p.val := ⟨_, rfl⟩
    have hAad : A = adjointAction (double g) ((LinearMap.single k (fun _ : Fin 2 => L) i) z) :=
      hAdef
    have h2 : ∀ q : ZMod 2, q + q = 0 := by decide
    have hPP : P ∘ₗ P = LinearMap.id := by
      have h3 := parityHom_pow_val_mul_pow_val (ab (double g)) p p
      rw [h2, ZMod.val_zero, pow_zero] at h3
      rw [hPdef]
      exact h3
    -- the coproduct of `adⁱ_z (Π^p c)`
    have e1 : comul (ab (double g)) (A (P c)) =
        TensorProduct.map (A ∘ₗ P) P (comul (ab (double g)) c) +
          TensorProduct.map LinearMap.id (A ∘ₗ P) (comul (ab (double g)) c) := by
      rw [hAad, comul_adjointAction (double g) hA, parityHom_pow_toLinearMap, ← hAad, ← hPdef,
        hPdef, ← map_parityHom_pow_comul, ← hPdef, TensorProduct.map_map, TensorProduct.map_map,
        hPP, LinearMap.id_comp]
    -- the values of the twisted derivatives at `z`
    have hT : ∀ (φ : Sym₂ g →ₗ[k] L) (b : Sym₂ g), adTwist g i φ b z = φ (A (P b)) := by
      intro φ b
      rw [adTwist_apply_of_mem g i φ b hz, hAdef, hPdef]
    -- the second summand is the first term of the right-hand side
    have k2 : ∀ t : Sym₂ g ⊗[k] Sym₂ g,
        TensorProduct.lift g.bracket (TensorProduct.map f (f' ∘ₗ A ∘ₗ P) t) =
          LinearMap.mul' k (Module.End k L)
            (TensorProduct.map (g.bracket ∘ₗ f) (adTwist g i f') t) z := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul a b =>
        simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.mul'_apply,
          Module.End.mul_apply, LinearMap.comp_apply, hT]
      | add t t' ht ht' => simp only [map_add, ht, ht', LinearMap.add_apply]
    -- the first summand is minus the second term, by one signed swap
    have k1 : TensorProduct.lift g.bracket
          (TensorProduct.map (f ∘ₗ A ∘ₗ P) (f' ∘ₗ P) (comul (ab (double g)) c)) =
        -(LinearMap.mul' k (Module.End k L)
            (TensorProduct.map (g.bracket ∘ₗ f') (adTwist g i f)
              (comul (ab (double g)) c)) z) := by
      have hsign : ∀ p i' j' : ZMod 2,
          (p.val * j'.val + (p + i').val * j'.val) % 2 = (i'.val * j'.val) % 2 := by decide
      have key := map_comul_eq_of_swap (g := ab (double g))
        (φ := TensorProduct.lift g.bracket ∘ₗ TensorProduct.map (f ∘ₗ A ∘ₗ P) (f' ∘ₗ P))
        (ψ := -(LinearMap.applyₗ z ∘ₗ LinearMap.mul' k (Module.End k L) ∘ₗ
          TensorProduct.map (g.bracket ∘ₗ f') (adTwist g i f))) ?_ c
      · simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.applyₗ_apply_apply]
          using key
      · intro i' j' a b ha hb
        have hPa : P a = (-1 : k) ^ (p.val * i'.val) • a := by
          rw [hPdef, parityHom_pow_of_mem ha]
        have hPb : P b = (-1 : k) ^ (p.val * j'.val) • b := by
          rw [hPdef, parityHom_pow_of_mem hb]
        have hx : f (A (P a)) ∈ g.part (p + i') := by
          rw [hPa, map_smul, map_smul]
          refine Submodule.smul_mem _ _ (hf _ _ ?_)
          rw [hAad]
          exact adjointAction_mem_part hA ha
        have hy : f' b ∈ g.part j' := hf' _ _ hb
        simp only [LinearMap.comp_apply, LinearMap.neg_apply, TensorProduct.map_tmul,
          TensorProduct.lift.tmul, LinearMap.mul'_apply, LinearMap.applyₗ_apply_apply,
          Module.End.mul_apply, hT]
        rw [hPb, map_smul, map_smul, g.bracket_skew _ _ _ _ hx hy, smul_neg, smul_neg,
          smul_smul, ← pow_add, neg_one_pow_eq_pow_mod_two, hsign,
          ← neg_one_pow_eq_pow_mod_two]
    rw [hT, convBracket_apply, e1, map_add, map_add, TensorProduct.map_map,
      TensorProduct.map_map, LinearMap.comp_id, k1, k2, LinearMap.sub_apply,
      LinearMap.sub_apply, convolve_apply, convolve_apply]
    abel
  refine LinearMap.ext fun c => LinearMap.ext fun z => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem (g := g) z
  rw [map_add, map_add, hom 0 a ha, hom 1 b hb]

end AdTwist

/-! ### `Θ̃` of a Lie series (Alekseev–Torossian, Remark 5.2) -/

section Dynkin

/-- The iterated commutator along a word with a last letter `z`. -/
theorem commWord_concat {R : Type*} [Ring R] {Y : Type*} (N : Y → R) (y : Y) (w : List Y)
    (z : Y) :
    KV.commWord N (y :: (w ++ [z])) =
      KV.commWord N (y :: w) * N z - N z * KV.commWord N (y :: w) := by
  simp only [KV.commWord, List.foldl_append, List.foldl_cons, List.foldl_nil]

omit [CharZero k] in
/-- An iterated commutator of the letters has no constant term. -/
theorem coeff_nil_commWord_gen (w : List (Fin 2)) :
    KV.Ass.coeff [] (KV.commWord (KV.Ass.gen (K := k)) w) = 0 := by
  cases w with
  | nil => simp [KV.commWord]
  | cons y w =>
    induction w using List.reverseRecOn with
    | nil => simp [KV.commWord, KV.Ass.coeff_gen]
    | append_singleton w z ih =>
      rw [commWord_concat, map_sub, KV.Ass.coeff_mul, KV.Ass.coeff_mul]
      simp [KV.Ass.coeff_gen]

/-- `Θ̃ⁱ` of the zero map. -/
theorem adTwist_zero (i : Fin 2) : adTwist g i (0 : Sym₂ g →ₗ[k] L) = 0 := by
  have h := adTwist_smul g i (0 : k) (0 : Sym₂ g →ₗ[k] L)
  rwa [zero_smul, zero_smul] at h

omit [CharZero k] in
/-- `ad ∘ x_j` is the value of the letter `j` at `ad ∘ x₀`, `ad ∘ x₁`. -/
theorem bracket_comp_lieGen (j : Fin 2) :
    g.bracket ∘ₗ lieGen (ab (double g)) (ab_bracket (double g)) coord j =
      (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) (KV.Ass.gen j)).ofConv := by
  rw [ev_gen]
  rfl

/-- `Θ̃ⁱ` of the iterated bracket of the coordinates along a word `w` is minus the value of
`(∂_i W) x_i`, `W` the iterated commutator of the letters along `w`. -/
theorem adTwist_brWord (i : Fin 2) (w : List (Fin 2)) :
    adTwist g i (brWord g (ab (double g))
        (lieGen (ab (double g)) (ab_bracket (double g)) coord) w) =
      -(ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
        (KV.Ass.partialDeriv i (KV.commWord KV.Ass.gen w) * KV.Ass.gen i)).ofConv := by
  cases w with
  | nil =>
    simp [brWord, KV.commWord, adTwist_zero]
  | cons y w =>
    induction w using List.reverseRecOn with
    | nil =>
      have hb : brWord g (ab (double g)) (lieGen (ab (double g)) (ab_bracket (double g)) coord)
          [y] = lieGen (ab (double g)) (ab_bracket (double g)) coord y := rfl
      have hc : KV.commWord (KV.Ass.gen (K := k)) [y] = KV.Ass.gen y := rfl
      rw [hb, adTwist_lieGen, hc, KV.Ass.partialDeriv_gen]
      split_ifs with h
      · rw [one_mul, bracket_comp_lieGen]
      · rw [zero_mul, map_zero, WithConv.ofConv_zero, neg_zero]
    | append_singleton w z ih =>
      have hR : KV.Ass.partialDeriv i (KV.commWord (KV.Ass.gen (K := k)) (y :: (w ++ [z]))) *
            KV.Ass.gen i =
          (if z = i then KV.commWord (KV.Ass.gen (K := k)) (y :: w) else 0) * KV.Ass.gen i -
            KV.Ass.gen z * (KV.Ass.partialDeriv i (KV.commWord (KV.Ass.gen (K := k)) (y :: w)) *
              KV.Ass.gen i) := by
        rw [commWord_concat, map_sub, KV.Ass.partialDeriv_mul_gen, KV.Ass.partialDeriv_mul,
          coeff_nil_commWord_gen, zero_smul, add_zero, sub_mul, mul_assoc]
      rw [brWord_append_singleton, adTwist_convBracket g i
        (brWord_mem_evenMaps (lieGen_mem_evenMaps (coord_mem_part g)) _)
        (lieGen_mem_evenMaps (coord_mem_part g) z), ih, adTwist_lieGen, bracket_comp_brWord,
        bracket_comp_lieGen g z, hR, map_sub, map_mul _ (KV.Ass.gen z), convolve_eq_mul,
        convolve_eq_mul]
      by_cases hzi : z = i
      · subst hzi
        rw [if_pos rfl, if_pos rfl, bracket_comp_lieGen]
        simp only [map_mul, WithConv.toConv_ofConv, WithConv.toConv_neg, WithConv.ofConv_neg,
          WithConv.ofConv_sub, mul_neg, neg_sub]
        abel
      · rw [if_neg hzi, if_neg hzi, zero_mul, map_zero]
        simp only [WithConv.toConv_ofConv, WithConv.toConv_neg, WithConv.ofConv_neg,
          WithConv.toConv_zero, WithConv.ofConv_zero, mul_neg, mul_zero, zero_sub, neg_neg]

/-- `Θ̃ⁱ` of a finite sum. -/
theorem adTwist_sum (i : Fin 2) {ι : Type*} (t : Finset ι) (F : ι → Sym₂ g →ₗ[k] L) :
    adTwist g i (∑ a ∈ t, F a) = ∑ a ∈ t, adTwist g i (F a) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, adTwist_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, adTwist_add, ih]

omit [CharZero k] in
/-- Two linear maps on `U(s)`, for a zero bracket, that agree on the homogeneous components of
every element are equal. -/
theorem linearMap_ext_degreeComp {W N : Type*} [AddCommGroup W] [Module k W] [AddCommGroup N]
    [Module k N] {s : LieSuperalgebraB k W} (hs : s.bracket = 0)
    {F G : UniversalEnveloping s →ₗ[k] N}
    (h : ∀ d u, F (degreeComp s hs d u) = G (degreeComp s hs d u)) : F = G := by
  ext u
  obtain ⟨N', hN⟩ := exists_degreeComp_eq_zero s hs u
  rw [← sum_degreeComp s hs u hN, map_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => h d u

omit [CharZero k] in
/-- The coefficients of `(∂_i a) x_i`: those of `a` on the words that end with the letter
`i`. -/
theorem coeff_partialDeriv_mul_gen (i : Fin 2) (a : KV.Ass k (Fin 2)) (w : List (Fin 2)) :
    KV.Ass.coeff w (KV.Ass.partialDeriv i a * KV.Ass.gen i) =
      if w.getLast? = some i then KV.Ass.coeff w a else 0 := by
  rw [KV.Ass.coeff_mul_gen]
  split_ifs with h
  · rw [KV.Ass.coeff_partialDeriv]
    congr 1
    rcases List.eq_nil_or_concat w with rfl | ⟨l, y, rfl⟩
    · simp at h
    · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.some.injEq] at h
      simp [h]
  · rfl

omit [CharZero k] in
/-- The coefficients of the term of degree `d` of a series, viewed as a series. -/
theorem coeff_lift_gen_component (d : ℕ) (f : KV.Ass k (Fin 2)) (w : List (Fin 2)) :
    KV.Ass.coeff w (FreeAlgebra.lift k (KV.Ass.gen : Fin 2 → KV.Ass k (Fin 2))
      (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d f)) =
      if w.length = d then KV.Ass.coeff w f else 0 := by
  rw [KV.Ass.coeff_eq_repr_component, KV.Ass.component_lift_gen_of_mem (KV.Ass.component_mem d f)]
  split_ifs with h
  · subst h
    rfl
  · simp

/-- `Θ̃ⁱ_{A_Φ} = -ev ((∂_i Φ) x_i)` for a Lie series `Φ`. -/
theorem adTwist_lieMap (i : Fin 2) {Φ : KV.Ass k (Fin 2)} (hΦ : Φ ∈ KV.lie k (Fin 2)) :
    adTwist g i (lieMap g (ab (double g)) (ab_bracket (double g)) coord Φ) =
      -(ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
        (KV.Ass.partialDeriv i Φ * KV.Ass.gen i)).ofConv := by
  refine linearMap_ext_degreeComp (ab_bracket (double g)) fun d u => ?_
  -- the left side on the component of degree `d`
  have h1 : adTwist g i (lieMap g (ab (double g)) (ab_bracket (double g)) coord Φ)
        (degreeComp (ab (double g)) (ab_bracket (double g)) d u) =
      adTwist g i (lieTerm g (ab (double g)) (ab_bracket (double g)) coord Φ d) u := by
    have hcomp : lieMap g (ab (double g)) (ab_bracket (double g)) coord Φ ∘ₗ
          degreeComp (ab (double g)) (ab_bracket (double g)) d =
        lieTerm g (ab (double g)) (ab_bracket (double g)) coord Φ d :=
      LinearMap.ext fun v => lieMap_degreeComp (g := g) (s := ab (double g))
        (hs := ab_bracket (double g)) (coord (k := k) (L := L)) Φ d v
    have h := LinearMap.congr_fun (adTwist_comp_degreeComp g i
      (lieMap g (ab (double g)) (ab_bracket (double g)) coord Φ) d) u
    rw [hcomp] at h
    exact h.symm
  -- Dynkin: the term of degree `d` of `Φ` as a combination of iterated commutators
  have h2 : FreeAlgebra.lift k (KV.Ass.gen : Fin 2 → KV.Ass k (Fin 2))
        (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d Φ) =
      (d : k)⁻¹ • ∑ w : Fin d → Fin 2, KV.Ass.coeff (List.ofFn w) Φ •
        KV.commWord (KV.Ass.gen (K := k)) (List.ofFn w) := by
    rw [KV.lift_eq_sum_commWord (KV.Ass.gen : Fin 2 → KV.Ass k (Fin 2))
      (KV.mem_lie_iff.1 hΦ d) (KV.Ass.component_mem d Φ)]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [KV.Ass.coeff_eq_repr_component, List.length_ofFn]
  -- the words that end with `i`
  have h3 : KV.Ass.partialDeriv i (FreeAlgebra.lift k (KV.Ass.gen : Fin 2 → KV.Ass k (Fin 2))
        (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d Φ)) * KV.Ass.gen i =
      FreeAlgebra.lift k (KV.Ass.gen : Fin 2 → KV.Ass k (Fin 2))
        (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d
          (KV.Ass.partialDeriv i Φ * KV.Ass.gen i)) := by
    apply KV.Ass.ext
    intro w
    rw [coeff_partialDeriv_mul_gen, coeff_lift_gen_component, coeff_lift_gen_component,
      coeff_partialDeriv_mul_gen]
    split_ifs <;> rfl
  -- evaluation of a polynomial
  have h4 : ∀ q : FreeAlgebra k (Fin 2),
      ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
        (FreeAlgebra.lift k (KV.Ass.gen : Fin 2 → KV.Ass k (Fin 2)) q) =
      FreeAlgebra.lift k (evGen (ab (double g)) (ab_bracket (double g)) (genEnd g)) q := by
    intro q
    have h : (ev (ab (double g)) (ab_bracket (double g)) (genEnd g)).comp
        (FreeAlgebra.lift k (KV.Ass.gen : Fin 2 → KV.Ass k (Fin 2))) =
        FreeAlgebra.lift k (evGen (ab (double g)) (ab_bracket (double g)) (genEnd g)) := by
      apply FreeAlgebra.hom_ext
      funext j
      simp [ev_gen]
    exact AlgHom.congr_fun h q
  rw [h1, lieTerm, adTwist_smul, adTwist_sum]
  simp only [adTwist_smul, adTwist_brWord g i]
  rw [LinearMap.neg_apply, ← piece_apply, piece_ev, ← h4, ← h3, h2]
  simp only [map_smul, map_sum, Finset.sum_mul, smul_mul_assoc, WithConv.ofConv_smul,
    WithConv.ofConv_sum, smul_neg, Finset.sum_neg_distrib, LinearMap.smul_apply,
    LinearMap.neg_apply, LinearMap.sum_apply]

end Dynkin

/-! ### Integration by parts against invariants -/

section IntegrationByParts

/-- The divergence `δ_u` of the tuple `u`, intrinsically: the sum over the two factors of the
supertrace of `z ↦ A_i (adⁱ_z c)`. -/
noncomputable def divFun (u : Fin 2 → KV.Ass k (Fin 2)) : Sym₂ g →ₗ[k] k :=
  ∑ i, g.supertrace ∘ₗ adTwist g i (tanLie g u i)

omit [CharZero k] in
/-- The convolution bracket of two even maps is skew. -/
theorem convBracket_skew {M : Type*} [AddCommGroup M] [Module k M] {h : LieSuperalgebraB k M}
    {f f' : UniversalEnveloping h →ₗ[k] L} (hf : f ∈ evenMaps g h) (hf' : f' ∈ evenMaps g h) :
    convBracket g h f f' = -convBracket g h f' f := by
  ext c
  rw [LinearMap.neg_apply, convBracket_apply, convBracket_apply]
  have key := map_comul_eq_of_swap (g := h)
    (φ := TensorProduct.lift g.bracket ∘ₗ TensorProduct.map f f')
    (ψ := -(TensorProduct.lift g.bracket ∘ₗ TensorProduct.map f' f)) (fun i j a b ha hb => by
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, TensorProduct.map_tmul,
        TensorProduct.lift.tmul]
      rw [g.bracket_skew i j _ _ (hf i a ha) (hf' j b hb), smul_neg]) c
  simpa using key

/-- The action of the `i`-th factor along the coproduct, through the coassociativity:
`∑ adⁱ_{f c'} c'' = ∑ ι (single i [f c', x_i c'']) c'''`. -/
theorem lift_adFactor_comul (i : Fin 2) (f : Sym₂ g →ₗ[k] L) (c : Sym₂ g) :
    TensorProduct.lift (adFactor g i ∘ₗ f) (comul (ab (double g)) c) =
      coderOf (ab (double g)) (LinearMap.single k (fun _ : Fin 2 => L) i ∘ₗ
        convBracket g (ab (double g)) f
          (lieGen (ab (double g)) (ab_bracket (double g)) coord i)) c := by
  have hR : ∀ s : Sym₂ g ⊗[k] Sym₂ g, TensorProduct.lift (adFactor g i ∘ₗ f) s =
      (LinearMap.mul' k (Sym₂ g) ∘ₗ TensorProduct.map
        (ι (ab (double g)) ∘ₗ LinearMap.single k (fun _ : Fin 2 => L) i ∘ₗ
          TensorProduct.lift g.bracket ∘ₗ TensorProduct.map f
            (lieGen (ab (double g)) (ab_bracket (double g)) coord i)) LinearMap.id)
        ((TensorProduct.assoc k _ _ _).symm
          (TensorProduct.map LinearMap.id (comul (ab (double g))) s)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a d =>
      rw [TensorProduct.lift.tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      change LinearMap.mul' k (Sym₂ g) (TensorProduct.map
          (ι (ab (double g)) ∘ₗ (double g).bracket
              ((LinearMap.single k (fun _ : Fin 2 => L) i) (f a)) ∘ₗ
            linearPart (ab (double g)) (ab_bracket (double g)))
          LinearMap.id (comul (ab (double g)) d)) = _
      generalize comul (ab (double g)) d = t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | tmul b d' =>
        simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
          LinearMap.id_apply, TensorProduct.assoc_symm_tmul, TensorProduct.lift.tmul, lieGen,
          double_bracket_single_left]
        rfl
      | add t t' ht ht' => simp only [map_add, TensorProduct.tmul_add, ht, ht']
    | add s s' hs hs' => simp only [map_add, hs, hs']
  rw [hR, ← comul_coassoc, LinearEquiv.symm_apply_apply, coderOf_apply]
  generalize comul (ab (double g)) c = s
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a d =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      LinearMap.id_apply, convBracket_apply]
  | add s s' hs hs' => simp only [map_add, hs, hs']

/-- `D_u c = -∑_i ∑ adⁱ_{A_i (c')} c''`. -/
theorem tanCoder_eq_neg_sum (u : Fin 2 → KV.Ass k (Fin 2)) (c : Sym₂ g) :
    tanCoder g u c =
      -∑ i, TensorProduct.lift (adFactor g i ∘ₗ tanLie g u i) (comul (ab (double g)) c) := by
  have hv : ∀ a : Sym₂ g, tanVec g u a =
      -∑ i, (LinearMap.single k (fun _ : Fin 2 => L) i)
        (convBracket g (ab (double g)) (tanLie g u i)
          (lieGen (ab (double g)) (ab_bracket (double g)) coord i) a) := by
    intro a
    funext j
    have hs := convBracket_skew g
      (lieGen_mem_evenMaps (hs := ab_bracket (double g)) (coord_mem_part g) j)
      (tanLie_mem_evenMaps (g := g) u j)
    simp only [tanVec, LinearMap.pi_apply, Pi.neg_apply, Finset.sum_apply,
      LinearMap.coe_single, Finset.sum_pi_single, Finset.mem_univ, if_true]
    rw [hs, LinearMap.neg_apply]
  simp only [lift_adFactor_comul, tanCoder, coderOf_apply]
  generalize comul (ab (double g)) c = s
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finset.sum_const_zero, neg_zero]
  | tmul a d =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      LinearMap.id_apply, hv, map_neg, map_sum, neg_mul, Finset.sum_mul]
  | add s s' hs hs' =>
    simp only [map_add, hs, hs', Finset.sum_add_distrib, neg_add]

omit [CharZero k] in
/-- The parity automorphism is an involution. -/
theorem parityHom_parityHom {M : Type*} [AddCommGroup M] [Module k M] (h : LieSuperalgebraB k M)
    (c : UniversalEnveloping h) : parityHom h (parityHom h c) = c := by
  induction c using induction_of_mem_part with
  | mem i c hc =>
    rw [parityHom_of_mem hc, map_smul, parityHom_of_mem hc, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_smul]
  | add c c' hc hc' => rw [map_add, map_add, hc, hc']

omit [CharZero k] in
/-- Every power of the parity automorphism is an involution. -/
theorem parityHom_pow_parityHom_pow {M : Type*} [AddCommGroup M] [Module k M]
    (h : LieSuperalgebraB k M) (n : ℕ) (c : UniversalEnveloping h) :
    (parityHom h ^ n) ((parityHom h ^ n) c) = c := by
  have h1 : parityHom h * parityHom h = 1 := AlgHom.ext fun c => parityHom_parityHom h c
  have h2 : parityHom h ^ n * parityHom h ^ n = 1 := by
    rw [← (Commute.refl (parityHom h)).mul_pow, h1, one_pow]
  exact DFunLike.congr_fun h2 c

/-- Moving the action of a homogeneous `z` across the coproduct of an invariant `P`:
`∑ φ (P') adⁱ_z P'' = -∑ φ (Π^p adⁱ_z P') P''` for `z` of degree `p` and a linear form `φ`. -/
theorem convolve_adFactor_of_mem_symmetricInvariants (i : Fin 2) {p : ZMod 2} {z : L}
    (hz : z ∈ g.part p) (φ : Sym₂ g →ₗ[k] k) {P : Sym₂ g}
    (hP : P ∈ symmetricInvariants (double g)) :
    convolve (ab (double g)) (Algebra.linearMap k (Sym₂ g) ∘ₗ φ) (adFactor g i z) P =
      -convolve (ab (double g)) (Algebra.linearMap k (Sym₂ g) ∘ₗ φ ∘ₗ
        (parityHom (ab (double g)) ^ p.val).toLinearMap ∘ₗ adFactor g i z) LinearMap.id P := by
  have hz' : (LinearMap.single k (fun _ : Fin 2 => L) i) z ∈ (double g).part p :=
    single_mem_part g i hz
  have h0 : adjointAction (double g) ((LinearMap.single k (fun _ : Fin 2 => L) i) z) P = 0 :=
    (mem_symmetricInvariants_iff P).1 hP _
  have h1 := comul_adjointAction (double g) hz' P
  rw [h0, map_zero] at h1
  have h2 := congrArg (LinearMap.mul' k (Sym₂ g) ∘ₗ TensorProduct.map
    (Algebra.linearMap k (Sym₂ g) ∘ₗ φ ∘ₗ (parityHom (ab (double g)) ^ p.val).toLinearMap)
    LinearMap.id) h1
  rw [map_zero, map_add] at h2
  have e1 : ∀ s : Sym₂ g ⊗[k] Sym₂ g,
      (LinearMap.mul' k (Sym₂ g) ∘ₗ TensorProduct.map
        (Algebra.linearMap k (Sym₂ g) ∘ₗ φ ∘ₗ (parityHom (ab (double g)) ^ p.val).toLinearMap)
        LinearMap.id) (TensorProduct.map
          (adjointAction (double g) ((LinearMap.single k (fun _ : Fin 2 => L) i) z))
          LinearMap.id s) =
      LinearMap.mul' k (Sym₂ g) (TensorProduct.map (Algebra.linearMap k (Sym₂ g) ∘ₗ φ ∘ₗ
        (parityHom (ab (double g)) ^ p.val).toLinearMap ∘ₗ adFactor g i z) LinearMap.id s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a d =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
        LinearMap.id_apply]
      rfl
    | add s s' hs hs' => simp only [map_add, hs, hs']
  have e2 : ∀ s : Sym₂ g ⊗[k] Sym₂ g,
      (LinearMap.mul' k (Sym₂ g) ∘ₗ TensorProduct.map
        (Algebra.linearMap k (Sym₂ g) ∘ₗ φ ∘ₗ (parityHom (ab (double g)) ^ p.val).toLinearMap)
        LinearMap.id) (TensorProduct.map (parityHom (ab (double g)) ^ p.val).toLinearMap
          (adjointAction (double g) ((LinearMap.single k (fun _ : Fin 2 => L) i) z)) s) =
      LinearMap.mul' k (Sym₂ g) (TensorProduct.map (Algebra.linearMap k (Sym₂ g) ∘ₗ φ)
        (adFactor g i z) s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a d =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply,
        LinearMap.id_apply, AlgHom.toLinearMap_apply, parityHom_pow_parityHom_pow]
      rfl
    | add s s' hs hs' => simp only [map_add, hs, hs']
  rw [e1, e2] at h2
  rw [convolve_apply, convolve_apply, eq_neg_iff_add_eq_zero, add_comm]
  exact h2.symm

variable [FiniteDimensional k L]

omit [CharZero k] in
/-- A finite-dimensional super vector space has a finite basis of homogeneous vectors. -/
theorem exists_homogeneous_basis :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k L) (ε : Fin n → ZMod 2), ∀ a, b a ∈ g.part (ε a) := by
  refine ⟨_, (((Module.finBasis k (g.part 0)).prod (Module.finBasis k (g.part 1))).map
    (Submodule.prodEquivOfIsCompl (g.part 0) (g.part 1) g.isCompl)).reindex finSumFinEquiv,
    fun a => Sum.elim (fun _ => 0) (fun _ => 1) (finSumFinEquiv.symm a), fun a => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
  beta_reduce
  generalize finSumFinEquiv.symm a = a'
  rcases a' with a₀ | a₁
  · rw [Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl']
    exact Submodule.add_mem _ (Submodule.coe_mem _) (Submodule.zero_mem _)
  · rw [Module.Basis.prod_apply, Sum.elim_inr, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply, Submodule.coe_prodEquivOfIsCompl']
    exact Submodule.add_mem _ (Submodule.zero_mem _) (Submodule.coe_mem _)

/-- Integration by parts: for an invariant `P` of `S(g × g)` and `f : S(g × g) → g`,
`∑ adⁱ_{f (P')} P'' = -∑ str (Θ̃ⁱ_f (P')) P''`. -/
theorem lift_adFactor_comul_of_mem_symmetricInvariants (i : Fin 2) (f : Sym₂ g →ₗ[k] L)
    {P : Sym₂ g} (hP : P ∈ symmetricInvariants (double g)) :
    TensorProduct.lift (adFactor g i ∘ₗ f) (comul (ab (double g)) P) =
      -convolve (ab (double g))
        (Algebra.linearMap k (Sym₂ g) ∘ₗ g.supertrace ∘ₗ adTwist g i f) LinearMap.id P := by
  classical
  obtain ⟨n, b, ε, hb⟩ := exists_homogeneous_basis g
  have h1 : ∀ s : Sym₂ g ⊗[k] Sym₂ g, TensorProduct.lift (adFactor g i ∘ₗ f) s =
      ∑ a, LinearMap.mul' k (Sym₂ g) (TensorProduct.map
        (Algebra.linearMap k (Sym₂ g) ∘ₗ b.coord a ∘ₗ f) (adFactor g i (b a)) s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, Finset.sum_const_zero]
    | tmul c d =>
      simp only [TensorProduct.lift.tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.comp_apply, Algebra.linearMap_apply, ← Algebra.smul_def,
        Module.Basis.coord_apply]
      conv_lhs => rw [← b.sum_repr (f c)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    | add s s' hs hs' => simp only [map_add, hs, hs', Finset.sum_add_distrib]
  have h2 : g.supertrace ∘ₗ adTwist g i f =
      ∑ a, b.coord a ∘ₗ f ∘ₗ (parityHom (ab (double g)) ^ (ε a).val).toLinearMap ∘ₗ
        adFactor g i (b a) := by
    ext c
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply]
    rw [LieSuper.supertrace_eq_matrix_supertrace g.part g.isCompl b ε hb,
      Matrix.supertrace_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.toMatrix_apply, Module.Basis.coord_apply]
    rcases ZMod.two_eq_zero_or_one (ε a) with h0 | h1
    · have hba : b a ∈ g.part 0 := h0 ▸ hb a
      rw [h0, ZMod.val_zero, pow_zero, pow_zero, one_mul, adTwist_apply_of_mem_zero g i f c hba]
      rfl
    · have hba : b a ∈ g.part 1 := h1 ▸ hb a
      have hp := adjointAction_parityHom (double g) (single_mem_part g i hba) c
      rw [ZMod.val_one, pow_one, neg_one_smul] at hp
      rw [h1, ZMod.val_one, pow_one, pow_one, adTwist_apply_of_mem_one g i f c hba]
      change _ * (b.repr (f (adjointAction (double g)
        ((LinearMap.single k (fun _ : Fin 2 => L) i) (b a)) (parityHom (ab (double g)) c)))) a = _
      rw [hp, map_neg, map_neg, Finsupp.neg_apply, neg_one_mul, neg_neg]
      rfl
  rw [h1, h2]
  simp only [← convolve_apply]
  rw [Finset.sum_congr rfl fun a _ =>
    convolve_adFactor_of_mem_symmetricInvariants g i (hb a) (b.coord a ∘ₗ f) hP,
    Finset.sum_neg_distrib, neg_inj]
  simp only [convolve_apply]
  generalize comul (ab (double g)) P = s
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | tmul c d =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      LinearMap.sum_apply, map_sum, Finset.sum_mul, LinearMap.id_apply]
  | add s s' hs hs' => simp only [map_add, hs, hs', Finset.sum_add_distrib]

/-- `D_u P = ∑ δ_u (P') P''` for an invariant `P`, with `δ_u` the divergence `divFun g u`. -/
theorem tanCoder_apply_eq_cap_divFun (u : Fin 2 → KV.Ass k (Fin 2)) {P : Sym₂ g}
    (hP : P ∈ symmetricInvariants (double g)) :
    tanCoder g u P =
      convolve (ab (double g)) (Algebra.linearMap k (Sym₂ g) ∘ₗ divFun g u) LinearMap.id P := by
  rw [tanCoder_eq_neg_sum, Finset.sum_congr rfl fun i _ =>
    lift_adFactor_comul_of_mem_symmetricInvariants g i (tanLie g u i) hP,
    Finset.sum_neg_distrib, neg_neg, divFun]
  simp only [convolve_apply]
  generalize comul (ab (double g)) P = s
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | tmul c d =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      LinearMap.sum_apply, map_sum, Finset.sum_mul, LinearMap.id_apply]
  | add s s' hs hs' => simp only [map_add, hs, hs', Finset.sum_add_distrib]

end IntegrationByParts

/-! ### The divergence is minus `τ (div u)` -/

section Divergence

variable [FiniteDimensional k L]

omit [CharZero k] [FiniteDimensional k L] in
/-- `trEvalLin` of a series without constant term is the supertrace of its value. -/
theorem trEvalLin_of_coeff_nil {Φ : KV.Ass k (Fin 2)} (h : KV.Ass.coeff [] Φ = 0) :
    trEvalLin g Φ =
      g.supertrace ∘ₗ (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) Φ).ofConv := by
  change g.supertrace ∘ₗ (ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
    (Φ - algebraMap k _ (KV.Ass.coeff [] Φ))).ofConv = _
  rw [h, map_zero, sub_zero]

/-- `δ_u = -τ (div u)` for a tangential derivation `u`. -/
theorem divFun_eq_neg_trEval_div (u : KV.tder k 2) :
    divFun g (u : Fin 2 → KV.Ass k (Fin 2)) =
      -trEval g (KV.div (u : Fin 2 → KV.Ass k (Fin 2))) := by
  have hu : ∀ i, (u : Fin 2 → KV.Ass k (Fin 2)) i ∈ KV.lie k (Fin 2) :=
    fun i => (KV.mem_tder_iff.1 u.2 i).1
  have h0 : ∀ i, KV.Ass.coeff []
      (KV.Ass.gen i * KV.Ass.partialDeriv i ((u : Fin 2 → KV.Ass k (Fin 2)) i)) = 0 :=
    fun i => KV.Ass.mem_degreeGE_one_iff.1
      (KV.Ass.mul_mem_degreeGE_left (KV.Ass.gen_mem_degreeGE_one i) _)
  rw [divFun, KV.div, ← neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.mul_apply', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tanLie, adTwist_lieMap g i (hu i), trEval_mk, trEvalLin_of_coeff_nil g (h0 i),
    supertrace_ev_mul_comm, LinearMap.comp_neg, neg_neg]

end Divergence

/-! ### `τ` and the tangential derivations -/

section TraceJac

variable [FiniteDimensional k L]

/-- `τ (tr (u Φ)) = τ (tr Φ) ∘ D_u`. -/
theorem trEval_tupleDer (u : KV.tder k 2) (Φ : KV.Ass k (Fin 2)) :
    trEval g (KV.tr.mk (KV.tupleDer (u : Fin 2 → KV.Ass k (Fin 2)) Φ)) =
      trEval g (KV.tr.mk Φ) ∘ₗ tanCoder g u := by
  have hu : ∀ i, (u : Fin 2 → KV.Ass k (Fin 2)) i ∈ KV.lie k (Fin 2) :=
    fun i => (KV.mem_tder_iff.1 u.2 i).1
  have h0 : KV.Ass.coeff [] (KV.tupleDer (u : Fin 2 → KV.Ass k (Fin 2)) Φ) = 0 :=
    KV.Ass.mem_degreeGE_one_iff.1 (KV.tupleDer_mem_degreeGE_succ _
      (KV.Ass.mem_degreeGE_iff.2 fun d hd => absurd hd (Nat.not_lt_zero d)))
  have h1 : KV.tupleDer (u : Fin 2 → KV.Ass k (Fin 2)) Φ =
      KV.tupleDer (u : Fin 2 → KV.Ass k (Fin 2)) (Φ - algebraMap k _ (KV.Ass.coeff [] Φ)) := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, KV.tupleDer_one, smul_zero, sub_zero]
  rw [trEval_mk, trEval_mk, trEvalLin_apply, trEvalLin_apply, h0, map_zero, sub_zero, h1,
    ev_genEnd_tupleDer g hu, LinearMap.comp_assoc]

omit [CharZero k] [FiniteDimensional k L] in
/-- `trEvalLin` of any series vanishes on the component of degree zero. -/
theorem trEvalLin_apply_degreeComp_zero (Φ : KV.Ass k (Fin 2)) (c : Sym₂ g) :
    trEvalLin g Φ (degreeComp (ab (double g)) (ab_bracket (double g)) 0 c) = 0 := by
  change g.supertrace ((ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
    (Φ - algebraMap k _ (KV.Ass.coeff [] Φ))).ofConv
      (degreeComp (ab (double g)) (ab_bracket (double g)) 0 c)) = 0
  rw [← piece_apply, piece_zero_apply, ev_apply_one, map_sub, KV.Ass.coeff_nil_algebraMap,
    sub_self, map_zero, smul_zero, map_zero]

omit [CharZero k] [FiniteDimensional k L] in
/-- `trEvalLin` on the component of a positive degree: the constant term does not enter. -/
theorem trEvalLin_apply_degreeComp_succ (Φ : KV.Ass k (Fin 2)) (n : ℕ) (c : Sym₂ g) :
    trEvalLin g Φ (degreeComp (ab (double g)) (ab_bracket (double g)) (n + 1) c) =
      g.supertrace ((piece (ab (double g)) (ab_bracket (double g)) (n + 1)
        (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) Φ)).ofConv c) := by
  change g.supertrace ((piece (ab (double g)) (ab_bracket (double g)) (n + 1)
    (ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
      (Φ - algebraMap k _ (KV.Ass.coeff [] Φ)))).ofConv c) = _
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_sub, map_smul, piece_one,
    if_neg (Nat.succ_ne_zero n), smul_zero, sub_zero]

omit [CharZero k] [FiniteDimensional k L] in
/-- `trEvalLin` of a sum of series on the component of degree `n`: only the terms up to `n`
enter. -/
theorem trEvalLin_sum_apply_degreeComp (F : ℕ → KV.Ass k (Fin 2)) (n : ℕ) (c : Sym₂ g) :
    trEvalLin g (KV.Ass.sum F) (degreeComp (ab (double g)) (ab_bracket (double g)) n c) =
      ∑ d ∈ Finset.range (n + 1),
        trEvalLin g (F d) (degreeComp (ab (double g)) (ab_bracket (double g)) n c) := by
  rcases n with _ | n
  · rw [trEvalLin_apply_degreeComp_zero]
    exact (Finset.sum_eq_zero fun d _ => trEvalLin_apply_degreeComp_zero g (F d) c).symm
  · rw [trEvalLin_apply_degreeComp_succ, piece_ev_sum, WithConv.ofConv_sum, LinearMap.sum_apply,
      map_sum]
    exact Finset.sum_congr rfl fun d _ => (trEvalLin_apply_degreeComp_succ g (F d) n c).symm

/-- `τ (tr (uᵐ Φ)) = τ (tr Φ) ∘ D_uᵐ`. -/
theorem trEval_tupleDer_pow (u : KV.tder k 2) (m : ℕ) (Φ : KV.Ass k (Fin 2)) :
    trEval g (KV.tr.mk ((KV.tupleDer (u : Fin 2 → KV.Ass k (Fin 2)) ^ m) Φ)) =
      trEval g (KV.tr.mk Φ) ∘ₗ tanCoder g u ^ m := by
  induction m generalizing Φ with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_eq_id, LinearMap.comp_id]
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, trEval_tupleDer, pow_succ', Module.End.mul_eq_comp,
      LinearMap.comp_assoc]

end TraceJac

/-! ### The three results on invariants, Jacobians and tangential automorphisms -/

section Tops

variable [FiniteDimensional k L]

/-- Integration by parts: on the invariants of `S(g × g)` the coderivation `D_u`
of a tangential derivation `u` is the cap product with minus the divergence of `u`. -/
theorem tanCoder_apply_of_mem_symmetricInvariants (u : KV.tder k 2) {P : Sym₂ g}
    (hP : P ∈ symmetricInvariants (double g)) :
    tanCoder g u P =
      convolve (ab (double g)) (Algebra.linearMap k (Sym₂ g) ∘ₗ
        (-trEval g (KV.div (u : Fin 2 → KV.Ass k (Fin 2))))) LinearMap.id P := by
  rw [← divFun_eq_neg_trEval_div]
  exact tanCoder_apply_eq_cap_divFun g u hP

/-- The evaluation `τ` of the Jacobian cocycle of a tangential derivation `u` is `jacOf` of the
coderivation `D_u` and the functional `-τ (div u)`. -/
theorem trEval_jac (u : KV.tder k 2) :
    trEval g (KV.jac (u : Fin 2 → KV.Ass k (Fin 2))) =
      jacOf (ab (double g)) (ab_bracket (double g)) (tanCoder g u)
        (-trEval g (KV.div (u : Fin 2 → KV.Ass k (Fin 2)))) := by
  have hdiv : KV.div (u : Fin 2 → KV.Ass k (Fin 2)) = KV.tr.mk (∑ i, KV.Ass.gen i *
      KV.Ass.partialDeriv i ((u : Fin 2 → KV.Ass k (Fin 2)) i)) := by
    rw [KV.div, map_sum, LinearMap.sum_apply]
    rfl
  refine LinearMap.ext fun c => ?_
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero (ab (double g)) (ab_bracket (double g)) c
  rw [← sum_degreeComp (ab (double g)) (ab_bracket (double g)) c hN, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [jacOf, byDegree_degreeComp, KV.jac, trEval_mk, trEvalLin_sum_apply_degreeComp,
    LinearMap.sum_apply, ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, LinearMap.smul_apply, ← trEval_mk, trEval_tupleDer_pow, hdiv, neg_neg,
    LinearMap.smul_apply]

/-- The evaluation `τ` intertwines the tangential automorphism `exp u` of cyclic words with the
coalgebra map `tanAut g u` of `S(g × g)`. -/
theorem trEval_tanExp (u : KV.tder k 2) (Φ : KV.Ass k (Fin 2)) :
    trEval g (KV.tr.mk (KV.tanExp (u : Fin 2 → KV.Ass k (Fin 2)) Φ)) =
      trEval g (KV.tr.mk Φ) ∘ₗ tanAut g u := by
  have hu : ∀ i, (u : Fin 2 → KV.Ass k (Fin 2)) i ∈ KV.lie k (Fin 2) :=
    fun i => (KV.mem_tder_iff.1 u.2 i).1
  have h0 : KV.Ass.coeff [] (KV.tanExp (u : Fin 2 → KV.Ass k (Fin 2)) Φ) =
      KV.Ass.coeff [] Φ := by
    rw [KV.coeff_tanExp]
    simp
  have h1 : KV.tanExp (u : Fin 2 → KV.Ass k (Fin 2)) Φ - algebraMap k _ (KV.Ass.coeff [] Φ) =
      KV.tanExp (u : Fin 2 → KV.Ass k (Fin 2)) (Φ - algebraMap k _ (KV.Ass.coeff [] Φ)) := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, KV.tanExp_apply_one]
  rw [trEval_mk, trEval_mk, trEvalLin_apply, trEvalLin_apply, h0, h1, ev_genEnd_tanExp g hu,
    LinearMap.comp_assoc]

end Tops

end Duflo
end LieSuper
