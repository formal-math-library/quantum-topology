import Canon.Lemmas.GarsideBaxter.Transfer.WeightEmbedding
import Canon.Lemmas.QuantumAffine.TypeOne

/-!
# Systems of eigenvalues of a module come from its simple factors

The coefficients of a transfer matrix commute with the maps of modules over the quantum affine
algebra, and a short exact sequence of modules gives a split short exact sequence of each weight
space.  Hence a system of joint eigenvalues of the matrices of a module on a weight space is one
of a simple subquotient on the weight space of the same weight, over any ring receiving `ℂ`.

## Main statements

* `GarsideBaxter.Transfer.transferCoefficient_natural`
* `GarsideBaxter.Transfer.exists_factor_eigen`: the descent for any natural family of matrices.
* `GarsideBaxter.Transfer.exists_factor_isEigenSystem`
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

section Matrices

/-- **Eigenvectors of an extension.** For matrices intertwined by a split exact pair, an
eigenvector of the middle gives one of the quotient, or of the subobject when its image in the
quotient vanishes. -/
theorem exists_eigen_of_split {R X l n p : Type*} [CommRing R] [Fintype l] [Fintype n] [Fintype p]
    [DecidableEq l] [DecidableEq n] {A : X → Matrix l l R} {B : X → Matrix n n R}
    {D : X → Matrix p p R} {ι : Matrix n l R} {π : Matrix p n R} {r : Matrix l n R}
    {s : Matrix n p R} (hι : ∀ x, B x * ι = ι * A x) (hπ : ∀ x, π * B x = D x * π)
    (hr : r * ι = 1) (hsplit : ι * r + s * π = 1) {μ : X → R} {w : n → R} (hw : w ≠ 0)
    (hμ : ∀ x, (B x).mulVec w = μ x • w) :
    (π.mulVec w ≠ 0 ∧ ∀ x, (D x).mulVec (π.mulVec w) = μ x • π.mulVec w) ∨
      (π.mulVec w = 0 ∧ r.mulVec w ≠ 0 ∧
        ∀ x, (A x).mulVec (r.mulVec w) = μ x • r.mulVec w) := by
  rcases ne_or_eq (π.mulVec w) 0 with h | h
  · exact Or.inl ⟨h, fun x => by rw [Matrix.mulVec_mulVec, ← hπ, ← Matrix.mulVec_mulVec, hμ,
      Matrix.mulVec_smul]⟩
  · have hwr : ι.mulVec (r.mulVec w) = w := by
      conv_rhs => rw [← Matrix.one_mulVec w, ← hsplit, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec w s, h, Matrix.mulVec_zero, add_zero]
      rw [Matrix.mulVec_mulVec]
    refine Or.inr ⟨h, fun h0 => hw (by rw [← hwr, h0, Matrix.mulVec_zero]), fun x => ?_⟩
    have hinj : ∀ {u u' : l → R}, ι.mulVec u = ι.mulVec u' → u = u' := fun {u u'} he => by
      have := congrArg r.mulVec he
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hr, Matrix.one_mulVec,
        Matrix.one_mulVec] at this
    refine hinj ?_
    rw [Matrix.mulVec_mulVec, ← hι, ← Matrix.mulVec_mulVec, hwr, hμ, Matrix.mulVec_smul, hwr]

/-- A short exact sequence of vector spaces splits compatibly. -/
theorem exists_splitting {K A B D : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup D] [Module K D] {f : A →ₗ[K] B} {g : B →ₗ[K] D}
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : Function.Exact f g) :
    ∃ (r : B →ₗ[K] A) (s : D →ₗ[K] B), r ∘ₗ f = LinearMap.id ∧
      f ∘ₗ r + s ∘ₗ g = LinearMap.id := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  have hr' : ∀ a, r (f a) = a := fun a => LinearMap.congr_fun hr a
  have hs' : ∀ d, g (s d) = d := fun d => LinearMap.congr_fun hs d
  refine ⟨r ∘ₗ (LinearMap.id - s ∘ₗ g), s, LinearMap.ext fun a => ?_, LinearMap.ext fun b => ?_⟩
  · simp [h.apply_apply_eq_zero a, hr']
  · obtain ⟨a, ha⟩ := (h (b - s (g b))).1 (by rw [map_sub, hs', sub_self])
    simp [← ha, hr']
    rw [ha]
    abel

end Matrices

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section Natural

variable {W W' : TypeOneModule C q}

omit [Fintype I] [DecidableEq I] in
/-- The action of the quantum loop algebra commutes with maps of modules. -/
theorem map_loopEnd (f : W →ₗ[QuantumAffine C q] W') (a : QuantumLoop C q) (w : W) :
    f (W.loopEnd a w) = W'.loopEnd a (f w) := by
  obtain ⟨u, rfl⟩ : ∃ u, toLoop C q u = a := RingQuot.mkAlgHom_surjective ℂ _ a
  rw [Baxter.loopEnd_toLoop_apply, Baxter.loopEnd_toLoop_apply, map_smul]

omit [Fintype I] [DecidableEq I] in
/-- Maps of modules preserve the weights. -/
theorem map_mem_weightSpace (f : W →ₗ[QuantumAffine C q] W') {z : I → ℤ} {w : W}
    (hw : w ∈ QuantumAffine.weightSpace C q W z) :
    f w ∈ QuantumAffine.weightSpace C q W' z := fun i => by
  rw [← map_smul, hw i, LinearMap.map_smul_of_tower]

/-- **The coefficients of transfer matrices are natural in the second module.** -/
theorem transferCoefficient_natural (hq : ¬ IsOfFinOrder q)
    (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) (h : ℂ)
    (V : ModuleCat.{0} (borel C q)) (m : ℕ) (y : I → ℤ) (f : W →ₗ[QuantumAffine C q] W') (w : W) :
    f (twistedTrace C q Θ h V W m y w) = twistedTrace C q Θ h V W' m y (f w) := by
  have hcartan : ∀ w : W, f (cartanFactor C q h y W w) = cartanFactor C q h y W' (f w) := by
    intro w
    induction (W.typeOne.2.symm ▸ Submodule.mem_top : w ∈ ⨆ z, QuantumAffine.weightSpace C q W z)
      using Submodule.iSup_induction' with
    | zero => simp
    | mem z v hv =>
      rw [cartanFactor_apply_of_mem hq h y W hv,
        cartanFactor_apply_of_mem hq h y W' (map_mem_weightSpace f hv), LinearMap.map_smul_of_tower]
    | add v v' _ _ ihv ihv' => simp [ihv, ihv']
  simp only [transferCoefficient_def, End.mul_apply, ← hcartan]
  induction Θ (imaginaryDegree C m) using TensorProduct.induction_on with
  | zero => simp
  | tmul b a => simp [LinearMap.map_smul_of_tower, map_loopEnd]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

end Natural

section Descent

variable (E : ∀ M : TypeOneModule C q, Submodule ℂ M)
  (hE : ∀ {A B : TypeOneModule C q} (f : A →ₗ[QuantumAffine C q] B) {a : A}, a ∈ E A → f a ∈ E B)

/-- The restriction of a map of modules to the subspaces `E`. -/
noncomputable def restrictMap {A B : TypeOneModule C q} (f : A →ₗ[QuantumAffine C q] B) :
    E A →ₗ[ℂ] E B :=
  (f.restrictScalars ℂ).restrict fun _ ha => hE f ha

omit [Fintype I] [DecidableEq I] in
/-- **The descent of eigenvalues to a simple factor.** Let the maps of modules send subspaces
`E M` into one another, surjections onto and injections reflecting membership, and intertwine
matrices on these subspaces.  Then a common eigenvector of the matrices of `W`, over a ring
receiving `ℂ`, gives one for a simple subquotient of `W`, with the same eigenvalues. -/
theorem exists_factor_eigen (hq : ¬ IsOfFinOrder q)
    (hsurj : ∀ {A B : TypeOneModule C q} {f : A →ₗ[QuantumAffine C q] B}, Function.Surjective f →
      ∀ b ∈ E B, ∃ a ∈ E A, f a = b)
    (hinj : ∀ {A B : TypeOneModule C q} {f : A →ₗ[QuantumAffine C q] B}, Function.Injective f →
      ∀ {a : A}, f a ∈ E B → a ∈ E A)
    {F X : Type*} [CommRing F] (g : ℂ →+* F)
    (mat : ∀ M : TypeOneModule C q,
      X → Matrix (Fin (finrank ℂ (E M))) (Fin (finrank ℂ (E M))) F)
    (hmat : ∀ {A B : TypeOneModule C q} (f : A →ₗ[QuantumAffine C q] B) (x : X),
      (LinearMap.toMatrix (finBasis ℂ (E A)) (finBasis ℂ (E B)) (restrictMap E hE f)).map g *
          mat A x =
        mat B x * (LinearMap.toMatrix (finBasis ℂ (E A)) (finBasis ℂ (E B))
          (restrictMap E hE f)).map g)
    (W : TypeOneModule C q) {n : Type*} [Fintype n] [DecidableEq n] (b : Basis n ℂ (E W))
    {B : X → Matrix n n F}
    (hB : ∀ {M : TypeOneModule C q} (f : W →ₗ[QuantumAffine C q] M) (x : X),
      (LinearMap.toMatrix b (finBasis ℂ (E M)) (restrictMap E hE f)).map g * B x =
        mat M x * (LinearMap.toMatrix b (finBasis ℂ (E M)) (restrictMap E hE f)).map g)
    {μ : X → F} {w : n → F} (hw : w ≠ 0) (hμ : ∀ x, (B x).mulVec w = μ x • w) :
    ∃ (N : Submodule (QuantumAffine C q) W) (R : Submodule (QuantumAffine C q) (W.ofQuotient N)),
      IsSimpleModule (QuantumAffine C q) R ∧
      ∀ {p : Type} [Fintype p] [DecidableEq p]
        (bR : Basis p ℂ (E ((W.ofQuotient N).ofSubmodule hq R))) (A : X → Matrix p p F),
        (∀ {M : TypeOneModule C q} (f : (W.ofQuotient N).ofSubmodule hq R →ₗ[QuantumAffine C q] M)
            (x : X), (LinearMap.toMatrix bR (finBasis ℂ (E M)) (restrictMap E hE f)).map g * A x =
          mat M x * (LinearMap.toMatrix bR (finBasis ℂ (E M)) (restrictMap E hE f)).map g) →
        ∃ u : p → F, u ≠ 0 ∧ ∀ x, (A x).mulVec u = μ x • u := by
  classical
  have : IsNoetherian (QuantumAffine C q) W := isNoetherian_of_tower ℂ inferInstance
  -- the image of the eigenvector in a quotient
  let bQ := fun N : Submodule (QuantumAffine C q) W => finBasis ℂ (E (W.ofQuotient N))
  let image := fun N : Submodule (QuantumAffine C q) W =>
    ((LinearMap.toMatrix b (bQ N) (restrictMap E hE (B := W.ofQuotient N) N.mkQ)).map g).mulVec w
  have hbot : image ⊥ ≠ 0 := by
    intro h0
    set f := restrictMap E hE (B := W.ofQuotient ⊥) (⊥ : Submodule (QuantumAffine C q) W).mkQ
    have hf : Function.Injective f := fun u u' he => Subtype.ext <| sub_eq_zero.1 <|
      (Submodule.mem_bot _).1 ((Submodule.Quotient.eq _).1 (congrArg Subtype.val he))
    obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
    refine hw ?_
    have := congrArg ((LinearMap.toMatrix (bQ ⊥) b r).map g).mulVec h0
    rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← LinearMap.toMatrix_comp, hr,
      LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  obtain ⟨N, hN, hmax⟩ := (IsWellFounded.wf (r := ((· > ·) :
    Submodule (QuantumAffine C q) W → Submodule (QuantumAffine C q) W → Prop))).has_min
      {N | image N ≠ 0} ⟨⊥, hbot⟩
  have hne : N ≠ ⊤ := by
    rintro rfl
    refine hN ?_
    have hz : restrictMap E hE (B := W.ofQuotient ⊤)
        (⊤ : Submodule (QuantumAffine C q) W).mkQ = 0 :=
      LinearMap.ext fun u => Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 Submodule.mem_top)
    simp [image, hz]
  have : Nontrivial (W.ofQuotient N) := Submodule.Quotient.nontrivial_iff.2 hne
  have : IsArtinian (QuantumAffine C q) (W.ofQuotient N) :=
    isArtinian_of_tower ℂ inferInstance
  obtain ⟨R, hR⟩ := IsAtomic.exists_atom (Submodule (QuantumAffine C q) (W.ofQuotient N))
  refine ⟨N, R, isSimpleModule_iff_isAtom.2 hR, fun {p} _ _ bR A hA => ?_⟩
  let S := (W.ofQuotient N).ofSubmodule hq R
  -- the quotient by `R` kills the image
  let N' : Submodule (QuantumAffine C q) W := R.comap N.mkQ
  have hle : N ≤ N' := fun u hu => by
    change N.mkQ u ∈ R
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 hu]
    exact R.zero_mem
  have hlt : N < N' := by
    refine lt_of_le_of_ne hle fun he => hR.1 (eq_bot_iff.2 fun x hx => ?_)
    obtain ⟨u, rfl⟩ := N.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero N).2 (he ▸ hx : u ∈ N)
  let π : W.ofQuotient N →ₗ[QuantumAffine C q] W.ofQuotient N' := N.mapQ N' LinearMap.id hle
  let ι : S →ₗ[QuantumAffine C q] W.ofQuotient N := R.subtype
  have hπs : Function.Surjective π := fun x => by
    obtain ⟨u, rfl⟩ := N'.mkQ_surjective x
    exact ⟨N.mkQ u, rfl⟩
  have hπι : Function.Exact ι π := fun x => by
    obtain ⟨u, rfl⟩ := N.mkQ_surjective x
    refine (Submodule.Quotient.mk_eq_zero N').trans ⟨fun hu => ⟨⟨_, hu⟩, rfl⟩, ?_⟩
    rintro ⟨⟨y, hy⟩, rfl : y = _⟩
    exact hy
  have hex : Function.Exact (restrictMap E hE ι) (restrictMap E hE π) := fun x => by
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (hπι (x : W.ofQuotient N)).1 (congrArg Subtype.val hx)
      exact ⟨⟨a, hinj R.subtype_injective (ha ▸ x.2 : ι a ∈ E (W.ofQuotient N))⟩, Subtype.ext ha⟩
    · rintro ⟨a, rfl⟩
      exact Subtype.ext (hπι.apply_apply_eq_zero (a : S))
  obtain ⟨r, s, hr, hsplit⟩ := exists_splitting (f := restrictMap E hE ι)
    (g := restrictMap E hE π)
    (fun u u' he => Subtype.ext (R.subtype_injective (congrArg Subtype.val he :)))
    (fun d => let ⟨a, ha, had⟩ := hsurj hπs d d.2; ⟨⟨a, ha⟩, Subtype.ext had⟩) hex
  have heig : ∀ x, (mat (W.ofQuotient N) x).mulVec (image N) = μ x • image N := fun x => by
    simp only [image]
    rw [Matrix.mulVec_mulVec]
    erw [← hB (M := W.ofQuotient N) N.mkQ x]
    rw [← Matrix.mulVec_mulVec, hμ, Matrix.mulVec_smul]
  rcases exists_eigen_of_split (A := A) (D := mat (W.ofQuotient N'))
      (ι := (LinearMap.toMatrix bR (bQ N) (restrictMap E hE ι)).map g)
      (π := (LinearMap.toMatrix (bQ N) (bQ N') (restrictMap E hE π)).map g)
      (r := (LinearMap.toMatrix (bQ N) bR r).map g)
      (s := (LinearMap.toMatrix (bQ N') (bQ N) s).map g)
      (fun x => (hA ι x).symm) (fun x => hmat π x)
      (by rw [← Matrix.map_mul, ← LinearMap.toMatrix_comp, hr, LinearMap.toMatrix_id,
        Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← Matrix.map_mul, ← Matrix.map_mul, ← LinearMap.toMatrix_comp,
        ← LinearMap.toMatrix_comp, ← Matrix.map_add _ (map_add _), ← map_add, hsplit,
        LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)])
      hN heig with ⟨hne', -⟩ | ⟨-, hu, hA'⟩
  · refine absurd hlt (hmax N' ?_)
    have hcomp : restrictMap E hE π ∘ₗ restrictMap E hE (B := W.ofQuotient N) N.mkQ =
        restrictMap E hE (B := W.ofQuotient N') N'.mkQ := rfl
    have himg : ((LinearMap.toMatrix (bQ N) (bQ N') (restrictMap E hE π)).map g).mulVec
        (image N) = image N' := by
      simp only [image]
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
      erw [← LinearMap.toMatrix_comp, hcomp]
    change image N' ≠ 0
    exact himg ▸ hne'
  · exact ⟨_, hu, hA'⟩

end Descent

section Blocks

variable {A B : TypeOneModule C q} (z : I → ℤ)

omit [DecidableEq I] in
/-- A surjection of modules is surjective on each weight space. -/
theorem exists_weightSpace_preimage (hq : ¬ IsOfFinOrder q) {f : A →ₗ[QuantumAffine C q] B}
    (hf : Function.Surjective f) {b : B} (hb : b ∈ QuantumAffine.weightSpace C q B z) :
    ∃ a ∈ QuantumAffine.weightSpace C q A z, f a = b := by
  have hproj : ∀ {M : TypeOneModule C q} {x : I → ℤ} {v : M},
      v ∈ QuantumAffine.weightSpace C q M x →
      ((componentProjection (QuantumAffine.weightSpace C q M) z v : M) =
        if x = z then v else 0) := by
    intro M x v hv
    have hind :=
      QuantumAffine.iSupIndep_weightSpace (C := C) (V := M) (Borel.not_isOfFinOrder_qPow hq)
    split_ifs with hx
    · subst hx
      exact componentProjection_apply_of_mem hind M.typeOne.2 hv
    · rw [componentProjection_apply_of_ne hind M.typeOne.2 hx hv]
      rfl
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨componentProjection (QuantumAffine.weightSpace C q A) z a, Subtype.coe_prop _, ?_⟩
  rw [show f a = (componentProjection (QuantumAffine.weightSpace C q B) z (f a) : B) by
    rw [hproj hb, if_pos rfl]]
  clear hb
  induction (A.typeOne.2.symm ▸ Submodule.mem_top : a ∈ ⨆ x, QuantumAffine.weightSpace C q A x)
    using Submodule.iSup_induction' with
  | zero => simp
  | mem x u hu =>
    rw [hproj hu, hproj (map_mem_weightSpace f hu)]
    split_ifs <;> simp
  | add u u' _ _ ih ih' => simp [ih, ih']

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} {F : Type*} [CommRing F] [Algebra ℂ F]

/-- A map of modules intertwines the matrices of the coefficients at any point of the torus. -/
theorem map_restrictMap_mul_coefficientMatrix (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ) {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (bA : Basis n ℂ (QuantumAffine.weightSpace C q A z))
    (bB : Basis p ℂ (QuantumAffine.weightSpace C q B z)) (f : A →ₗ[QuantumAffine C q] B)
    (V : TypeOneModule C q) (m : ℕ) (v : I → Fˣ) :
    (LinearMap.toMatrix bA bB (restrictMap (fun M : TypeOneModule C q =>
          QuantumAffine.weightSpace C q M z) (fun g _ hg => map_mem_weightSpace g hg) f)).map
            (algebraMap ℂ F) *
        (coefficientMatrix Θ h A hq bA V m).map (torusEval v) =
      (coefficientMatrix Θ h B hq bB V m).map (torusEval v) *
        (LinearMap.toMatrix bA bB (restrictMap (fun M : TypeOneModule C q =>
          QuantumAffine.weightSpace C q M z) (fun g _ hg => map_mem_weightSpace g hg) f)).map
            (algebraMap ℂ F) := by
  rw [map_coefficientMatrix_eq_sum bA hq, map_coefficientMatrix_eq_sum bB hq,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 3
  refine LinearMap.ext fun u => Subtype.ext ?_
  change f (weightBlock A z (twistedTrace C q Θ h (Borel.restrict C q V) A m y) u : A) =
    (weightBlock B z (twistedTrace C q Θ h (Borel.restrict C q V) B m y)
      ⟨f u, map_mem_weightSpace f u.2⟩ : B)
  rw [coe_weightBlock_apply hq (fun w hw => transferCoefficient_mem_weightSpace hq hΘ h _ A m y hw),
    coe_weightBlock_apply hq (fun w hw => transferCoefficient_mem_weightSpace hq hΘ h _ B m y hw),
    transferCoefficient_natural hq]

end Blocks

/-- **A system of eigenvalues comes from a simple factor.** A common eigenvector, over a
commutative ring receiving `ℂ`, of the coefficient matrices of `W` at a point of the torus on
the weight space of weight `z` gives one for a simple subquotient of `W` with the same
eigenvalues. -/
theorem exists_factor_isEigenSystem (hq : ¬ IsOfFinOrder q) {e₀ : borel C q}
    {f₀ : QuantumLoop C q} {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ) {F : Type*} [CommRing F] [Algebra ℂ F]
    (v : I → Fˣ) (W : TypeOneModule C q) {z : I → ℤ} {n : Type*} [Fintype n] [DecidableEq n]
    (b : Basis n ℂ (QuantumAffine.weightSpace C q W z)) {μ : TypeOneModule C q → ℕ → F}
    {w : n → F} (hw : w ≠ 0)
    (hμ : ∀ V m, ((coefficientMatrix Θ h W hq b V m).map (torusEval v)).mulVec w = μ V m • w) :
    ∃ (N : Submodule (QuantumAffine C q) W) (R : Submodule (QuantumAffine C q) (W.ofQuotient N)),
      IsSimpleModule (QuantumAffine C q) R ∧
      ∀ {p : Type} [Fintype p] [DecidableEq p]
        (bR : Basis p ℂ (QuantumAffine.weightSpace C q ((W.ofQuotient N).ofSubmodule hq R) z)),
        ∃ u : p → F, u ≠ 0 ∧ ∀ V m,
          ((coefficientMatrix Θ h ((W.ofQuotient N).ofSubmodule hq R) hq bR V m).map
            (torusEval v)).mulVec u = μ V m • u := by
  classical
  obtain ⟨N, R, hR, H⟩ := exists_factor_eigen (fun M : TypeOneModule C q =>
      QuantumAffine.weightSpace C q M z) (fun g _ hg => map_mem_weightSpace g hg) hq
    (fun hf _ hb => exists_weightSpace_preimage z hq hf hb)
    (fun {_ _ _} hf {a} ha i => hf (by rw [map_smul, ha i, LinearMap.map_smul_of_tower]))
    (algebraMap ℂ F)
    (fun M (x : TypeOneModule C q × ℕ) =>
      (coefficientMatrix Θ h M hq (finBasis ℂ _) x.1 x.2).map (torusEval v))
    (fun f x => map_restrictMap_mul_coefficientMatrix z hq hΘ h _ _ f x.1 x.2 v) W b
    (B := fun x => (coefficientMatrix Θ h W hq b x.1 x.2).map (torusEval v))
    (fun f x => map_restrictMap_mul_coefficientMatrix z hq hΘ h b _ f x.1 x.2 v)
    (μ := fun x => μ x.1 x.2) hw fun x => hμ x.1 x.2
  refine ⟨N, R, hR, fun {p} _ _ bR => ?_⟩
  obtain ⟨u, hu, hA⟩ := H bR
    (fun x => (coefficientMatrix Θ h _ hq bR x.1 x.2).map (torusEval v))
    fun f x => map_restrictMap_mul_coefficientMatrix z hq hΘ h bR _ f x.1 x.2 v
  exact ⟨u, hu, fun V m => hA (V, m)⟩

end GarsideBaxter.Transfer
