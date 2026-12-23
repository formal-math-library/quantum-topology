/-
Words and shifted identities in gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.CommutingComplexes
import Canon.Lemmas.FoamCategories.Invariance.GlExtremal
import Canon.Lemmas.FoamCategories.Invariance.KilledGl

/-!
# Words in `gl_m` without unbounded weights

* `FoamCat.killedWord`: the shifted 1-morphism of a word.
* `FoamCat.nonempty_killedWord_comp`: composites are concatenations.
* `FoamCat.isTriangular_killedUnit`: the shifts of the identity of a weight are triangular.
* `FoamCat.commutesAlong_killedWord`: a family of complexes that commutes along the letters of a
  word commutes along the word.
* `FoamCat.nonempty_homotopyEquiv_identity_of_word`: if a word leads to a weight where the family
  is the identity and back with a non-zero factorial multiplicity, the family is the identity at
  the start.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- The hom categories without unbounded weights are linear. -/
instance killedHomLinear (a b : KilledGl k n m) : Linear k (a ⟶ b) :=
  letI := completedLinear (k := k) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
    (c := glBubble k m) (C := glCartan m) (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (hQ0 := fun i => glQ_self k i) (hQ := glQ_isWeightedHomogeneous k)
    (weightOf a.as) (weightOf b.as)
  instLinearObjectQuotient (killedObjects (k := k) (α := glRoot m)
    (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m)
    {nu | ¬ IsBounded n nu} (weightOf a.as) (weightOf b.as)) k

variable (n) in
/-- The shifted 1-morphism of a word between two weights. -/
abbrev killedWord (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) :
    killedWeight (k := k) n lam ⟶ killedWeight n mu :=
  (toKilled (k := k) n lam mu).obj (Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
    (homMk w hw : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam ⟶
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu) t)

/-- The composite of two words is their concatenation. -/
theorem nonempty_killedWord_comp (w v : List (Letter (Fin (m - 1)))) (lam mu nu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (hv : wordAct (act (glRoot m)) v mu = nu)
    (hvw : wordAct (act (glRoot m)) (v ++ w) lam = nu) (t s : ℤ) :
    Nonempty (killedWord (k := k) n w lam mu hw t ≫ killedWord n v mu nu hv s ≅
      killedWord n (v ++ w) lam nu hvw (t + s)) := by
  let f : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam ⟶
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu := homMk w hw
  let g : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu ⟶
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) nu := homMk v hv
  let P : GlCompletedHom (k := k) lam mu := Shifted.shiftObj f t
  let R : GlCompletedHom (k := k) mu nu := Shifted.shiftObj g s
  have e₀ : karoubiHComp P R = karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P R :=
    Idempotents.Karoubi.ext rfl ((Category.comp_id _).trans
      ((hcomp₂_eq_matCompMap (k := k) _ _).trans (Category.id_comp _).symm))
  let e : karComp (Shifted.shiftObj f t) (Shifted.shiftObj g s) ≅
      Shifted.shiftObj (B := CategorifiedGl.Diagrams k m) (f ≫ g) (t + s) :=
    karOfIdemComp _ _ _ _ _ _ ≪≫ karOfIdemIso _ _ (𝟙 _) (𝟙 _)
      (Subtype.ext (show 𝟙 _ ≫ 𝟙 _ = hcomp₂B (𝟙 f) (𝟙 g) by
        rw [hcomp₂_idB, Category.id_comp])) (Category.id_comp _)
  exact ⟨(toKilled (k := k) n lam nu).mapIso (eqToIso e₀ ≪≫ e)⟩

/-- The shifts of the identity of a weight form a triangular family. -/
theorem isTriangular_killedUnit (lam : Fin m → ℤ) :
    IsTriangular k fun s : ℤ => killedWord (k := k) n [] lam lam rfl s :=
  isTriangular_killed (k := k) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
    (c := glBubble k m) (C := glCartan m) (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (hQ0 := fun i => glQ_self k i) (hQ := glQ_isWeightedHomogeneous k) (lam := lam)
    {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)

/-- The unshifted empty word is the identity. -/
theorem killedWord_nil (lam : Fin m → ℤ) :
    killedWord (k := k) n [] lam lam rfl 0 = 𝟙 (killedWeight n lam) := by
  refine congrArg (toKilled (k := k) n lam lam).obj (Idempotents.Karoubi.ext rfl ?_)
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  funext a b
  exact (matOne_id_apply (B := Shifted (CategorifiedGl.Diagrams k m)) (Shifted.mk
    (U.obj k (glRoot m)
    (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam)) a b).symm

/-- A family of complexes commutes along a word if it commutes along each of its letters. -/
theorem commutesAlong_killedWord
    (X : ∀ nu : Fin m → ℤ, BoundedHomComplex (killedWeight (k := k) n nu) (killedWeight n nu)) :
    ∀ (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
      (hw : wordAct (act (glRoot m)) w lam = mu),
    (∀ (u : List (Letter (Fin (m - 1)))) (l : Letter (Fin (m - 1)))
      (v : List (Letter (Fin (m - 1)))), w = u ++ l :: v → ∀ (nu nu' : Fin m → ℤ)
        (hl : wordAct (act (glRoot m)) [l] nu = nu'),
        wordAct (act (glRoot m)) v lam = nu →
          CommutesAlong (X nu) (X nu') (killedWord n [l] nu nu' hl 0)) →
    CommutesAlong (X lam) (X mu) (killedWord n w lam mu hw 0)
  | [], lam, mu, hw, _ => by
    obtain rfl : lam = mu := hw
    rw [killedWord_nil]
    exact ⟨(HomotopyEquiv.ofIso (hcompComplexLeftUnitor _)).trans
      ((HomotopyEquiv.ofIso (hcompComplexSingleIso _ _)).trans (HomotopyEquiv.ofIso
        ((NatIso.mapHomologicalComplex
          (NatIso.ofComponents (fun W => ρ_ W) fun η => rightUnitor_naturality η) _).app _ ≪≫
          (Functor.mapHomologicalComplexIdIso _ _).app _))).symm⟩
  | l :: v, lam, mu, hw, h => by
    have hl : wordAct (act (glRoot m)) [l] (wordAct (act (glRoot m)) v lam) = mu := by
      simpa [wordAct_cons] using hw
    obtain ⟨e⟩ := nonempty_killedWord_comp (k := k) (n := n) v [l] lam _ mu rfl hl hw 0 0
    refine ((commutesAlong_killedWord X v lam _ rfl fun u l' v' he => h (l :: u) l' v'
      (by rw [he, List.cons_append])).trans (h [] l v rfl _ _ hl rfl)).of_iso ?_
    exact e ≪≫ eqToIso (by rw [add_zero]; rfl)

/-- A word with a quantum factorial multiplicity is not zero. -/
theorem prod_qFactorial_ne_zero (w : List (ℤˣ × Fin (m - 1) × ℕ)) :
    (w.map fun l => qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod ≠ 0 := by
  intro h
  have h₁ := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  rw [map_list_prod, map_zero, List.map_map, List.prod_eq_zero_iff, List.mem_map] at h₁
  obtain ⟨l, -, hl⟩ := h₁
  simp only [Function.comp_apply, map_qFactorial] at hl
  have hu : Units.map ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) :
      LaurentPolynomial ℤ →+* ℤ) :
      LaurentPolynomial ℤ →* ℤ)
      (colourVar (glCartan m) l.2.1) = 1 := by
    ext
    simp [colourVar]
  rw [hu] at hl
  simp [qFactorial, qInt_one_unit, Finset.prod_eq_zero_iff] at hl
  obtain ⟨a, -, ha⟩ := hl
  omega

/-- **Cancellation along a word.**  If a family of complexes commutes along the letters of a word
`w` from `λ` to a weight where it is the identity, and `v w` has the factorial multiplicity at
`λ`, then the family is the identity at `λ`. -/
theorem nonempty_homotopyEquiv_identity_of_word
    (X : ∀ nu : Fin m → ℤ, BoundedHomComplex (killedWeight (k := k) n nu) (killedWeight n nu))
    (lam mu : Fin m → ℤ) (v w : List (ℤˣ × ℕ × ℕ))
    (hw : wordAct (act (glRoot m)) (plainWord (nodeWord m w)) lam = mu)
    (hv : wordAct (act (glRoot m)) (plainWord (nodeWord m v)) mu = lam)
    (hX : Nonempty (HomotopyEquiv (X mu).1 (identityComplex (killedWeight n mu)).1))
    (hcomm : ∀ (u : List (Letter (Fin (m - 1)))) (l : Letter (Fin (m - 1)))
      (r : List (Letter (Fin (m - 1)))), plainWord (nodeWord m w) = u ++ l :: r →
        ∀ (nu nu' : Fin m → ℤ) (hl : wordAct (act (glRoot m)) [l] nu = nu'),
          wordAct (act (glRoot m)) r lam = nu →
            CommutesAlong (X nu) (X nu') (killedWord n [l] nu nu' hl 0))
    (hm : HasFactorialMultiplicity k n lam (v ++ w)) :
    Nonempty (HomotopyEquiv (X lam).1 (identityComplex (killedWeight n lam)).1) := by
  have hp : plainWord (nodeWord m (v ++ w)) =
      plainWord (nodeWord m v) ++ plainWord (nodeWord m w) := by
    simp [nodeWord_append, plainWord]
  have hvw : wordAct (act (glRoot m)) (plainWord (nodeWord m v) ++ plainWord (nodeWord m w)) lam =
      lam := wordAct_append_of_eq hw hv
  obtain ⟨e⟩ := nonempty_killedWord_comp (k := k) (n := n) _ _ lam mu lam hw hv hvw 0 0
  refine nonempty_homotopyEquiv_identity_of_commutesAlong
    (fun s => killedWord (k := k) n [] lam lam rfl s) (isTriangular_killedUnit lam)
    (fun s t => (nonempty_killedWord_comp [] [] lam lam lam rfl rfl rfl t s).some ≪≫
      eqToIso (by rw [add_comm t s]; rfl))
    (eqToIso (killedWord_nil lam)) (g := killedWord n (plainWord (nodeWord m v)) mu lam hv 0)
    (commutesAlong_killedWord X _ lam mu hw hcomm) hX
    (prod_qFactorial_ne_zero (nodeWord m (v ++ w))) (HasMultiplicity.of_iso e ?_)
  have := hm (by rw [hp]; exact hvw) 0
  simp only [LaurentPolynomial.T_zero, one_mul] at this
  rw [add_zero]
  simp only [hp] at this
  exact this

end FoamCat

end
