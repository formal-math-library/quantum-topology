import Canon.Lemmas.KhovanovRozansky.ChiParameter
import Canon.Lemmas.KhovanovRozansky.Moves.CrossingNormalForm
import Canon.Lemmas.KhovanovRozansky.Moves.CrossingRep
import Canon.Lemmas.MatrixFactorization.GlueSplitting
import Canon.Lemmas.MatrixFactorization.GlueTensor
import Canon.Lemmas.MatrixFactorization.MatrixBaseChangeSubst

/-!
# Gluing a crossing on top of two strands

Let `N` be a graded factorization over interface variables `μ` with a potential `w`, and let a
crossing be glued on top of the strands `p ≠ q`: its incoming variables are the interface
variables `x_p`, `x_q`, and its outgoing variables are new boundary variables that take the
names of `p` and `q`.  Vertex by vertex, the result is a base change of `N` along a matrix
representation of the polynomial ring over itself:

* gluing the resolution `Γ¹` with a wide edge is the base change along the representation of
  the wide edge on the free module with the basis `1`, `t`, where `(t - x_p)(t - x_q) = 0`;
* gluing the oriented resolution `Γ⁰` is the base change along the identity representation;
* the maps `χ₀`, `χ₁` between the resolutions become the homomorphisms of representations
  `1 ↦ t - x_q` and `t ↦ x_p`.

The proof writes the two resolutions in their normal forms `{α β, γ} ⊗ {a', b'}` and
`{α, β γ} ⊗ {a', b'}`, excludes one incoming variable through the linear row `{a', b'}` and the
other one through the row with the monic second entry `γ`, resp. `β γ`, and identifies the
resulting representations on the quotients by `t - x_p` and `(t - x_p)(t - x_q)`.

## Main definitions and results

* `MatrixFactorization.attachRowNatIso`: gluing to a factorization of the form
  `{α, g}{j} ⊗ {a, x_{i₀} - c}`, as a base change; `glueFunctorMap_comp_attachRowHom`: its
  naturality in the row.
* `KhovanovRozansky.glueResolutionOneIso`, `KhovanovRozansky.glueResolutionZeroIso`: the two
  resolutions of a crossing.
* `KhovanovRozansky.glueFunctorMap_chiZeroB_comp_hom`,
  `KhovanovRozansky.glueFunctorMap_chiOneB_comp_hom`: the maps `χ₀` and `χ₁`.
-/

open CategoryTheory MvPolynomial

namespace MatrixFactorization

/-- Gluing keeps homotopies of homomorphisms of the fixed graded factorization. -/
theorem Homotopic.glueFunctorMap_app {κ μ lam : Type} {n : ℕ} {w₁ : MvPolynomial μ ℚ}
    {u₀ : MvPolynomial lam ℚ} {w : MvPolynomial κ ℚ} (k : μ → lam) (f₀ : κ → lam)
    (hf₀ : Function.Injective f₀) (hB : rename k w₁ + u₀ = rename f₀ w)
    {B B' : GradedFactorization lam n u₀} {ψ ψ' : B ⟶ B'}
    (h : GradedFactorization.Homotopic ψ ψ') (N : GradedFactorization μ n w₁) :
    GradedFactorization.Homotopic ((glueFunctorMap k f₀ hf₀ hB ψ).app N)
      ((glueFunctorMap k f₀ hf₀ hB ψ').app N) := by
  obtain ⟨h2, hh2, e2⟩ := h.tensorMap_right ((renameFunctor k n w₁).obj N)
  exact GradedFactorization.Homotopic.restrict f₀ hf₀ ⟨h2, hh2, e2⟩

section AttachRow

variable {μ lam : Type} {n : ℕ} {w : MvPolynomial μ ℚ} {u₀ u a : MvPolynomial lam ℚ}
  (k : μ → lam) {f₂ : Option μ → lam} (hf₂ : Function.Injective f₂) {i₀ : lam}
  (hi₀ : ∀ i, i ∉ Set.range f₂ ↔ i = i₀) {c : MvPolynomial (Option μ) ℚ} (hc : HasDegree c 2)
  {k₂ : ℤ} (ha : HasDegree a k₂)
  (hb : HasDegree (X i₀ - rename f₂ c : MvPolynomial lam ℚ) (2 * (n + 1) - k₂))
  (hRK : u + a * (X i₀ - rename f₂ c) = u₀)
  (hB : rename k w + u₀ = rename (f₂ ∘ some) w)

include hRK hB in
/-- If the potential `u₀` of the glued factorization is the sum of the potentials `u` of a row
and `a (x_{i₀} - c)` of a linear row, then the potential of the interface plus these two is the
potential of the boundary, renamed in two stages. -/
theorem attach_potential_eq :
    rename k w + u + a * (X i₀ - rename f₂ c) = rename f₂ (rename some w) := by
  rw [add_assoc, hRK, hB, rename_rename]

section Row

variable {α g : MvPolynomial lam ℚ} {k₁ : ℤ} (hα : HasDegree α k₁)
  (hg : HasDegree g (2 * (n + 1) - k₁)) (hαg : α * g = u) (j : ℤ)
  {B : GradedFactorization lam n u₀}
  (e : B ≅ ((((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j).tensor
      (koszul n a (X i₀ - rename f₂ c) k₂ ha hb)).ofEq hRK)
  {ρ : MatRep (Option μ) μ (substOutside f₂ c (rename k w)) w}
  (D : ρ.Division some (substOutside f₂ c g))
  (ρ' : MatRep μ μ w w) (e' : ρ.C ≃ ρ'.C) (hdeg : ∀ x, ρ'.deg (e' x) = ρ.deg x + j)
  (hX : ∀ i x x', ρ'.toAlgHom (X i) (e' x) (e' x')
    = ρ.toAlgHom (substOutside f₂ c (rename k (X i))) x x')

/-- **Gluing to a row and a linear row.**  Let `B ≅ {α, g}{j} ⊗ {a, x_{i₀} - c}` be a graded
factorization over the variables `lam`, where `x_{i₀}` is the only variable outside the image of
`f₂ : Option μ → lam`, and let the quotient by the image of `g` under the substitution
`x_{i₀} ↦ c` be free over the polynomial ring in the boundary variables `μ`, with the
representation `ρ`.  If a representation `ρ'` of the polynomial ring in the interface variables
is `ρ`, with its degrees raised by `j`, composed with the renaming `k` and the substitution, then
gluing a graded factorization `N` over the interface variables to `B` maps to the base change
of `N` along `ρ'`: restrict in two stages, exclude `x_{i₀}` through the linear row and the
variable `none` through the row `{α, g}{j}`. -/
noncomputable def attachRowHom (N : GradedFactorization μ n w) :
    (glueFunctor k (f₂ ∘ some) (hf₂.comp (Option.some_injective μ)) hB B).obj N
      ⟶ N.matBaseChange ρ' :=
  (GradedFactorization.restrictTensorSplitIso (Option.some_injective μ) hf₂ _ hRK e hB
      (attach_potential_eq k hRK hB) ((renameFunctor k n w).obj N)).hom
    ≫ twoRowExclusionHom hf₂ hi₀ hc ha hb (Option.some_injective μ)
      (attach_potential_eq k hRK hB) hα hg hαg j D ((renameFunctor k n w).obj N)
    ≫ (GradedFactorization.matBaseChangeSubstIso (rename k) (hasDegree_rename_X k)
      (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) (ρ.degShift j) ρ' e' hdeg hX N).hom

/-- Gluing to a row and a linear row is the base change along `ρ'`, in the homotopy
category. -/
noncomputable def attachRowIso (N : GradedFactorization μ n w) :
    (toHmfAll μ n w).obj
        ((glueFunctor k (f₂ ∘ some) (hf₂.comp (Option.some_injective μ)) hB B).obj N)
      ≅ (toHmfAll μ n w).obj (N.matBaseChange ρ') :=
  (toHmfAll μ n w).mapIso
      (GradedFactorization.restrictTensorSplitIso (Option.some_injective μ) hf₂ _ hRK e hB
        (attach_potential_eq k hRK hB) ((renameFunctor k n w).obj N))
    ≪≫ twoRowExclusionIso hf₂ hi₀ hc ha hb (Option.some_injective μ)
      (attach_potential_eq k hRK hB) hα hg hαg j D ((renameFunctor k n w).obj N)
    ≪≫ (toHmfAll μ n w).mapIso
      (GradedFactorization.matBaseChangeSubstIso (rename k) (hasDegree_rename_X k)
        (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) (ρ.degShift j) ρ' e' hdeg hX N)

/-- The isomorphism in the homotopy category is the class of the homomorphism. -/
theorem attachRowIso_hom (N : GradedFactorization μ n w) :
    (attachRowIso k hf₂ hi₀ hc ha hb hRK hB hα hg hαg j e D ρ' e' hdeg hX N).hom
      = (toHmfAll μ n w).map
        (attachRowHom k hf₂ hi₀ hc ha hb hRK hB hα hg hαg j e D ρ' e' hdeg hX N) := by
  show (toHmfAll μ n w).map
        (GradedFactorization.restrictTensorSplitIso (Option.some_injective μ) hf₂ _ hRK e hB
          (attach_potential_eq k hRK hB) ((renameFunctor k n w).obj N)).hom
      ≫ (twoRowExclusionIso hf₂ hi₀ hc ha hb (Option.some_injective μ)
        (attach_potential_eq k hRK hB) hα hg hαg j D ((renameFunctor k n w).obj N)).hom
      ≫ (toHmfAll μ n w).map
        (GradedFactorization.matBaseChangeSubstIso (rename k) (hasDegree_rename_X k)
          (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) (ρ.degShift j) ρ' e' hdeg hX
          N).hom
    = (toHmfAll μ n w).map
      ((GradedFactorization.restrictTensorSplitIso (Option.some_injective μ) hf₂ _ hRK e hB
          (attach_potential_eq k hRK hB) ((renameFunctor k n w).obj N)).hom
        ≫ twoRowExclusionHom hf₂ hi₀ hc ha hb (Option.some_injective μ)
          (attach_potential_eq k hRK hB) hα hg hαg j D ((renameFunctor k n w).obj N)
        ≫ (GradedFactorization.matBaseChangeSubstIso (rename k) (hasDegree_rename_X k)
          (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) (ρ.degShift j) ρ' e' hdeg hX
          N).hom)
  rw [twoRowExclusionIso_hom, Functor.map_comp]
  exact congrArg (_ ≫ ·) ((toHmfAll μ n w).map_comp _ _).symm

/-- Gluing to a row and a linear row is natural in the factorization over the interface
variables. -/
theorem attachRowHom_naturality {N N' : GradedFactorization μ n w} (φ : N ⟶ N') :
    (glueFunctor k (f₂ ∘ some) (hf₂.comp (Option.some_injective μ)) hB B).map φ
        ≫ attachRowHom k hf₂ hi₀ hc ha hb hRK hB hα hg hαg j e D ρ' e' hdeg hX N'
      = attachRowHom k hf₂ hi₀ hc ha hb hRK hB hα hg hαg j e D ρ' e' hdeg hX N
        ≫ GradedFactorization.matBaseChangeMap ρ' φ := by
  have e1 := GradedFactorization.restrictTensorSplitIso_hom_naturality (Option.some_injective μ)
    hf₂ _ hRK e hB (attach_potential_eq k hRK hB) ((renameFunctor k n w).map φ)
  have e2 := twoRowExclusionHom_naturality hf₂ hi₀ hc ha hb (Option.some_injective μ)
    (attach_potential_eq k hRK hB) hα hg hαg j D ((renameFunctor k n w).map φ)
  have e3 := GradedFactorization.matBaseChangeSubstIso_hom_naturality (rename k)
    (hasDegree_rename_X k) (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) (ρ.degShift j)
    ρ' e' hdeg hX φ
  refine Subtype.ext (LinearMap.ext fun t => ?_)
  have e1' := LinearMap.congr_fun (congrArg Subtype.val e1) t
  have e2' := LinearMap.congr_fun (congrArg Subtype.val e2)
    ((GradedFactorization.restrictTensorSplitIso (Option.some_injective μ) hf₂ _ hRK e hB
      (attach_potential_eq k hRK hB) ((renameFunctor k n w).obj N)).hom.1 t)
  have e3' := LinearMap.congr_fun (congrArg Subtype.val e3)
    ((twoRowExclusionHom hf₂ hi₀ hc ha hb (Option.some_injective μ)
      (attach_potential_eq k hRK hB) hα hg hαg j D ((renameFunctor k n w).obj N)).1
      ((GradedFactorization.restrictTensorSplitIso (Option.some_injective μ) hf₂ _ hRK e hB
        (attach_potential_eq k hRK hB) ((renameFunctor k n w).obj N)).hom.1 t))
  exact (congrArg (GradedFactorization.matBaseChangeSubstIso (rename k) (hasDegree_rename_X k)
      (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) (ρ.degShift j) ρ' e' hdeg hX N').hom.1
    ((congrArg (twoRowExclusionHom hf₂ hi₀ hc ha hb (Option.some_injective μ)
      (attach_potential_eq k hRK hB) hα hg hαg j D ((renameFunctor k n w).obj N')).1 e1').trans
        e2')).trans e3'

/-- Gluing to a row and a linear row is the base change along `ρ'`: a natural isomorphism of
functors to the homotopy category. -/
noncomputable def attachRowNatIso :
    glueFunctor k (f₂ ∘ some) (hf₂.comp (Option.some_injective μ)) hB B ⋙ toHmfAll μ n w ≅
      matBaseChangeFunctor ρ' n ⋙ toHmfAll μ n w :=
  NatIso.ofComponents
    (fun N => attachRowIso k hf₂ hi₀ hc ha hb hRK hB hα hg hαg j e D ρ' e' hdeg hX N)
    (fun {N N'} φ => by
      rw [attachRowIso_hom, attachRowIso_hom]
      exact ((toHmfAll μ n w).map_comp _ _).symm.trans
        ((congrArg (toHmfAll μ n w).map
          (attachRowHom_naturality k hf₂ hi₀ hc ha hb hRK hB hα hg hαg j e D ρ' e' hdeg hX φ)).trans
          ((toHmfAll μ n w).map_comp _ _)))

/-- The components of the natural isomorphism are the classes of the homomorphisms. -/
theorem attachRowNatIso_hom_app (N : GradedFactorization μ n w) :
    (attachRowNatIso k hf₂ hi₀ hc ha hb hRK hB hα hg hαg j e D ρ' e' hdeg hX).hom.app N
      = (toHmfAll μ n w).map
        (attachRowHom k hf₂ hi₀ hc ha hb hRK hB hα hg hαg j e D ρ' e' hdeg hX N) :=
  attachRowIso_hom k hf₂ hi₀ hc ha hb hRK hB hα hg hαg j e D ρ' e' hdeg hX N

end Row

section RowMap

variable {α g α' g' : MvPolynomial lam ℚ} {k₁ k₁' : ℤ} (hα : HasDegree α k₁)
  (hg : HasDegree g (2 * (n + 1) - k₁)) (hα' : HasDegree α' k₁')
  (hg' : HasDegree g' (2 * (n + 1) - k₁')) (hαg : α * g = u) (hαg' : α' * g' = u) (j j' : ℤ)
  (p q : MvPolynomial lam ℚ) (hp : HasDegree p (j - j')) (hq : HasDegree q (j - j' + (k₁' - k₁)))
  (h₁ : α * q = p * α') (h₂ : g * p = q * g')
  {B B' : GradedFactorization lam n u₀}
  (e : B ≅ ((((koszul n α g k₁ hα hg).ofEq hαg).gradingShift j).tensor
      (koszul n a (X i₀ - rename f₂ c) k₂ ha hb)).ofEq hRK)
  (eB' : B' ≅ ((((koszul n α' g' k₁' hα' hg').ofEq hαg').gradingShift j').tensor
      (koszul n a (X i₀ - rename f₂ c) k₂ ha hb)).ofEq hRK)
  (ψ : B ⟶ B')
  (hψ : ψ ≫ eB'.hom = e.hom ≫ (ofEqFunctor hRK).map (GradedFactorization.tensorMap
    (koszulHom n hα hg hα' hg' hαg hαg' j j' p q hp hq h₁ h₂)
    (𝟙 (koszul n a (X i₀ - rename f₂ c) k₂ ha hb))))
  {ρ₁ ρ₂ : MatRep (Option μ) μ (substOutside f₂ c (rename k w)) w}
  (D₁ : ρ₁.Division some (substOutside f₂ c g)) (D₂ : ρ₂.Division some (substOutside f₂ c g'))
  (ρ₁' ρ₂' : MatRep μ μ w w) (e₁ : ρ₁.C ≃ ρ₁'.C) (e₂ : ρ₂.C ≃ ρ₂'.C)
  (hdeg₁ : ∀ x, ρ₁'.deg (e₁ x) = ρ₁.deg x + j) (hdeg₂ : ∀ x, ρ₂'.deg (e₂ x) = ρ₂.deg x + j')
  (hX₁ : ∀ i x x', ρ₁'.toAlgHom (X i) (e₁ x) (e₁ x')
    = ρ₁.toAlgHom (substOutside f₂ c (rename k (X i))) x x')
  (hX₂ : ∀ i x x', ρ₂'.toAlgHom (X i) (e₂ x) (e₂ x')
    = ρ₂.toAlgHom (substOutside f₂ c (rename k (X i))) x x')
  (Φ' : ρ₁' ⟶ ρ₂')
  (hΦ' : ∀ x' x, Φ'.1 (e₂ x') (e₁ x) = D₁.mulMatrix D₂ (substOutside f₂ c p) x' x)

include hψ hΦ' in
/-- **Gluing to a row and a linear row is natural in the row.**  A homomorphism `B ⟶ B'` that
is a diagonal map `(p, q) : {α, g}{j} → {α', g'}{j'}` of the rows induces, on the base changes,
the homomorphism given by an intertwining matrix `Φ'` that is the matrix of the multiplication
by the image of `p`, from the quotient by the image of `g` to the quotient by the image of
`g'`. -/
theorem glueFunctorMap_comp_attachRowHom (N : GradedFactorization μ n w) :
    (glueFunctorMap k (f₂ ∘ some) (hf₂.comp (Option.some_injective μ)) hB ψ).app N
        ≫ attachRowHom k hf₂ hi₀ hc ha hb hRK hB hα' hg' hαg' j' eB' D₂ ρ₂' e₂ hdeg₂ hX₂ N
      = attachRowHom k hf₂ hi₀ hc ha hb hRK hB hα hg hαg j e D₁ ρ₁' e₁ hdeg₁ hX₁ N
        ≫ matBaseChangeHom Φ' N := by
  have hu : substOutside f₂ c g' ∣ substOutside f₂ c p * substOutside f₂ c g :=
    Dvd.intro_left (substOutside f₂ c q) (by rw [mul_comm _ (substOutside f₂ c g), ← map_mul,
      ← map_mul, h₂])
  have e1 := GradedFactorization.restrictTensorSplitIso_hom_comm (Option.some_injective μ)
    hf₂ _ hRK e eB' hB (attach_potential_eq k hRK hB) ψ
    (koszulHom n hα hg hα' hg' hαg hαg' j j' p q hp hq h₁ h₂) hψ ((renameFunctor k n w).obj N)
  have e2 := twoRowExclusionHom_koszulHom hf₂ hi₀ hc ha hb (Option.some_injective μ)
    (attach_potential_eq k hRK hB) hα hg hα' hg' hαg hαg' j j' p q hp hq h₁ h₂ D₁ D₂
    (D₁.mulHom D₂ hu (hp.map_algHom _ (hasDegree_substOutside_X hf₂ hc)))
    (by rw [MatRep.Division.mulHom_val]; exact D₁.mulMatrix_mulVec_one D₂ hu)
    ((renameFunctor k n w).obj N)
  have e3 := GradedFactorization.matBaseChangeSubstIso_hom_comm (rename k)
    (hasDegree_rename_X k) (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc)
    (ρ₁ := ρ₁.degShift j) (ρ₂ := ρ₂.degShift j') e₁ e₂ hdeg₁ hdeg₂ hX₁ hX₂
    (D₁.mulHom D₂ hu (hp.map_algHom _ (hasDegree_substOutside_X hf₂ hc))) Φ' hΦ' N
  refine Subtype.ext (LinearMap.ext fun t => ?_)
  have e1' := LinearMap.congr_fun (congrArg Subtype.val e1) t
  have e2' := LinearMap.congr_fun (congrArg Subtype.val e2)
    ((GradedFactorization.restrictTensorSplitIso (Option.some_injective μ) hf₂ _ hRK e hB
      (attach_potential_eq k hRK hB) ((renameFunctor k n w).obj N)).hom.1 t)
  have e3' := LinearMap.congr_fun (congrArg Subtype.val e3)
    ((twoRowExclusionHom hf₂ hi₀ hc ha hb (Option.some_injective μ)
      (attach_potential_eq k hRK hB) hα hg hαg j D₁ ((renameFunctor k n w).obj N)).1
      ((GradedFactorization.restrictTensorSplitIso (Option.some_injective μ) hf₂ _ hRK e hB
        (attach_potential_eq k hRK hB) ((renameFunctor k n w).obj N)).hom.1 t))
  exact (congrArg (GradedFactorization.matBaseChangeSubstIso (rename k) (hasDegree_rename_X k)
      (substOutside f₂ c) (hasDegree_substOutside_X hf₂ hc) (ρ₂.degShift j') ρ₂' e₂ hdeg₂ hX₂
        N).hom.1
    ((congrArg (twoRowExclusionHom hf₂ hi₀ hc ha hb (Option.some_injective μ)
      (attach_potential_eq k hRK hB) hα' hg' hαg' j' D₂ ((renameFunctor k n w).obj N)).1
        e1').trans e2')).trans e3'

end RowMap

end AttachRow

end MatrixFactorization

namespace KhovanovRozansky

open MatrixFactorization

variable {μ lam : Type} {n : ℕ}

section Middle

variable (k f₀ : μ → lam) (p q : μ)

/-- The place, among the variables of a crossing glued on top of the strands `p`, `q`, of the
variables that are left after the exclusion of the incoming variable `x_{k q}` of the crossing:
the new variable `t` is the other incoming variable `x_{k p}`, and the boundary variables are
where `f₀` puts them. -/
def crossingMiddle : Option μ → lam := fun o => o.elim (k p) f₀

variable {k f₀ p q}

/-- The variables left after the exclusion have different places. -/
theorem crossingMiddle_injective (hf₀ : Function.Injective f₀)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) :
    Function.Injective (crossingMiddle k f₀ p) := by
  have hkp : k p ∉ Set.range f₀ := (hout (k p)).2 (Or.inl rfl)
  rintro (_ | m) (_ | m') h
  · rfl
  · exact absurd ⟨m', h.symm⟩ hkp
  · exact absurd ⟨m, h⟩ hkp
  · exact congrArg some (hf₀ h)

/-- The excluded variable is the incoming variable `x_{k q}` of the crossing. -/
theorem notMem_range_crossingMiddle_iff (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q)
    (hkpq : k p ≠ k q) (i : lam) : i ∉ Set.range (crossingMiddle k f₀ p) ↔ i = k q := by
  constructor
  · intro hi
    have h1 : i ∉ Set.range f₀ := fun ⟨m, hm⟩ => hi ⟨some m, hm⟩
    rcases (hout i).1 h1 with h | h
    · exact absurd ⟨none, h.symm⟩ hi
    · exact h
  · rintro rfl ⟨o, ho⟩
    cases o with
    | none => exact hkpq ho
    | some m => exact (hout (k q)).2 (Or.inr rfl) ⟨m, ho⟩

variable (p q)

/-- The polynomial `x_p + x_q - t` that replaces the excluded incoming variable of a crossing on
top of the strands `p`, `q`. -/
noncomputable def crossingElim : MvPolynomial (Option μ) ℚ := X (some p) + X (some q) - X none

/-- The polynomial `x_p + x_q - t` is homogeneous of degree `2`. -/
theorem hasDegree_crossingElim : HasDegree (crossingElim p q) 2 :=
  ((HasDegree.X _).add (HasDegree.X _)).sub (HasDegree.X _)

end Middle

section Exclusion

variable (k f₀ : μ → lam) (hf₀ : Function.Injective f₀) (p q : μ)
  (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)

include hf₀ hout hkpq in
/-- The exclusion takes `β = x₁ - x₃` to `t - x_q`. -/
theorem substOutside_crossingMiddle_X_sub_X :
    substOutside (crossingMiddle k f₀ p) (crossingElim p q) (X (f₀ p) - X (k q))
      = X none - X (some q) := by
  have hf₂ := crossingMiddle_injective (q := q) hf₀ hout
  rw [map_sub, show substOutside (crossingMiddle k f₀ p) (crossingElim p q) (X (f₀ p))
      = X (some p) from substOutside_X_apply _ hf₂ (some p),
    substOutside_X_of_notMem _ ((notMem_range_crossingMiddle_iff hout hkpq _).2 rfl),
    crossingElim]
  ring

include hf₀ hout in
/-- The exclusion takes `γ = x₄ - x₁` to `t - x_p`. -/
theorem substOutside_crossingMiddle_X_sub_X' :
    substOutside (crossingMiddle k f₀ p) (crossingElim p q) (X (k p) - X (f₀ p))
      = X none - X (some p) := by
  have hf₂ := crossingMiddle_injective (q := q) hf₀ hout
  rw [map_sub, show substOutside (crossingMiddle k f₀ p) (crossingElim p q) (X (f₀ p))
      = X (some p) from substOutside_X_apply _ hf₂ (some p),
    show substOutside (crossingMiddle k f₀ p) (crossingElim p q) (X (k p))
      = X none from substOutside_X_apply _ hf₂ none]

/-- The linear row `{a', b'}` of the normal form of a crossing on top of the strands `p`, `q`
has the second entry `x_{k q} - (x_{f₀ p} + x_{f₀ q} - x_{k p})`. -/
theorem X_sub_rename_crossingElim :
    (X (k q) - rename (crossingMiddle k f₀ p) (crossingElim p q) : MvPolynomial lam ℚ)
      = -1 * (X (f₀ p) + X (f₀ q) - X (k q) - X (k p)) := by
  rw [crossingElim, map_sub, map_add, rename_X, rename_X, rename_X]
  show X (k q) - (X (f₀ p) + X (f₀ q) - X (k p)) = _
  ring

/-- The second entry of the linear row is homogeneous of degree `2`. -/
theorem hasDegree_X_sub_rename_crossingElim (n : ℕ) :
    HasDegree (X (k q) - rename (crossingMiddle k f₀ p) (crossingElim p q) : MvPolynomial lam ℚ)
      (2 * (n + 1) - 2 * n) :=
  ((HasDegree.X _).sub ((hasDegree_crossingElim p q).rename _)).congr (by ring)

/-- The first entry `-(u₁ + x₁ u₂)` of the linear row is homogeneous of degree `2 n`. -/
theorem hasDegree_neg_one_mul_wideEdge (n : ℕ) (i₁ i₂ i₃ i₄ : lam) :
    HasDegree (-1 * (wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄)
      + X i₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)) : MvPolynomial lam ℚ) (2 * n) :=
  (HasDegree.one.neg.mul ((hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄).add
    (((HasDegree.X i₁).mul (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄)).congr (by ring)))).congr
    (by ring)

variable (w : MvPolynomial μ ℚ)
  (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) (k q) (k p) = rename f₀ w)

include hf₀ hout hkpq hB in
/-- After the exclusion of the incoming variable `x_{k q}`, the potential of the interface plus
the potential `u₂ (t - x_q)(t - x_p)` of the row of the wide edge is the potential of the
boundary. -/
theorem substOutside_rename_add_wideEdgeU₂_mul :
    substOutside (crossingMiddle k f₀ p) (crossingElim p q) (rename k w)
        + substOutside (crossingMiddle k f₀ p) (crossingElim p q)
            (wideEdgeU₂ n (X (f₀ p)) (X (f₀ q)) (X (k q)) (X (k p)))
          * monicOutside (some : μ → Option μ) none (wideCoeff p q)
      = rename some w := by
  have h := substOutside_add_eq_of_add_mul_eq (crossingMiddle_injective (q := q) hf₀ hout)
    (notMem_range_crossingMiddle_iff hout hkpq)
    (attach_potential_eq k
      (crossingRowPotential_add (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q)) hB)
  rw [monicOutside_wideCoeff, mul_comm (X none - X (some p)),
    ← substOutside_crossingMiddle_X_sub_X k f₀ hf₀ p q hout hkpq,
    ← substOutside_crossingMiddle_X_sub_X' k f₀ hf₀ p q hout, ← map_mul, ← map_mul]
  exact h

include hf₀ hout hkpq hB in
/-- After the exclusion of the incoming variable `x_{k q}`, the potential of the interface plus
the potential `u₂ (t - x_q) (t - x_p)` of the row of the oriented resolution is the potential of
the boundary. -/
theorem substOutside_rename_add_wideEdgeU₂_mul' :
    substOutside (crossingMiddle k f₀ p) (crossingElim p q) (rename k w)
        + substOutside (crossingMiddle k f₀ p) (crossingElim p q)
            (wideEdgeU₂ n (X (f₀ p)) (X (f₀ q)) (X (k q)) (X (k p)) * (X (f₀ p) - X (k q)))
          * monicOutside (some : μ → Option μ) none (arcCoeff p)
      = rename some w := by
  have h := substOutside_add_eq_of_add_mul_eq (crossingMiddle_injective (q := q) hf₀ hout)
    (notMem_range_crossingMiddle_iff hout hkpq)
    (attach_potential_eq k
      (crossingRowPotential_add (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q)) hB)
  rw [monicOutside_arcCoeff, ← substOutside_crossingMiddle_X_sub_X' k f₀ hf₀ p q hout,
    ← map_mul, mul_assoc]
  exact h

/-- Division with remainder by the image `(t - x_q) (t - x_p)` of the second entry of the row of
the resolution with a wide edge. -/
noncomputable def crossingWideDivision :
    (companionRep (Option.some_injective μ) notMem_range_some_iff (wideCoeff p q)
      (hasDegree_wideCoeff p q)
      (substOutside_rename_add_wideEdgeU₂_mul (n := n) k f₀ hf₀ p q hout hkpq w hB)).Division some
      (substOutside (crossingMiddle k f₀ p) (crossingElim p q)
        ((X (f₀ p) - X (k q)) * (X (k p) - X (f₀ p)))) :=
  (companionDivision (Option.some_injective μ) notMem_range_some_iff (wideCoeff p q)
    (hasDegree_wideCoeff p q)
    (substOutside_rename_add_wideEdgeU₂_mul (n := n) k f₀ hf₀ p q hout hkpq w hB)).ofEq
    (by rw [map_mul, substOutside_crossingMiddle_X_sub_X k f₀ hf₀ p q hout hkpq,
      substOutside_crossingMiddle_X_sub_X' k f₀ hf₀ p q hout, monicOutside_wideCoeff, mul_comm])

/-- Division with remainder by the image `t - x_p` of the second entry of the row of the
oriented resolution. -/
noncomputable def crossingArcDivision :
    (companionRep (Option.some_injective μ) notMem_range_some_iff (arcCoeff p)
      (hasDegree_arcCoeff p)
      (substOutside_rename_add_wideEdgeU₂_mul' (n := n) k f₀ hf₀ p q hout hkpq w hB)).Division
        some
      (substOutside (crossingMiddle k f₀ p) (crossingElim p q) (X (k p) - X (f₀ p))) :=
  (companionDivision (Option.some_injective μ) notMem_range_some_iff (arcCoeff p)
    (hasDegree_arcCoeff p)
    (substOutside_rename_add_wideEdgeU₂_mul' (n := n) k f₀ hf₀ p q hout hkpq w hB)).ofEq
    (by rw [substOutside_crossingMiddle_X_sub_X' k f₀ hf₀ p q hout, monicOutside_arcCoeff])

end Exclusion

section Glue

variable [DecidableEq μ] (k f₀ : μ → lam) (hf₀ : Function.Injective f₀) (p q : μ)
  (hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
  (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)

include hf₀ hk hout hkpq in
/-- The renaming of the interface variables followed by the exclusion of the incoming variable
`x_{k q}` of the crossing is the substitution `x_p ↦ t`, `x_q ↦ x_p + x_q - t`. -/
theorem substOutside_crossingMiddle_rename (P : MvPolynomial μ ℚ) :
    substOutside (crossingMiddle k f₀ p) (crossingElim p q) (rename k P) = crossSubst p q P := by
  have hf₂ := crossingMiddle_injective (q := q) hf₀ hout
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := (substOutside (crossingMiddle k f₀ p) (crossingElim p q)).comp (rename k))
    (g := crossSubst p q) fun m => ?_) P
  rw [AlgHom.comp_apply, rename_X, crossSubst_X]
  by_cases hmp : m = p
  · rw [if_pos hmp, hmp]
    exact substOutside_X_apply _ hf₂ none
  · rw [if_neg hmp]
    by_cases hmq : m = q
    · rw [if_pos hmq, hmq]
      exact substOutside_X_of_notMem _ ((notMem_range_crossingMiddle_iff hout hkpq _).2 rfl)
    · rw [if_neg hmq, hk m hmp hmq]
      exact substOutside_X_apply _ hf₂ (some m)

variable (w : MvPolynomial μ ℚ) (hw : rename (Equiv.swap p q) w = w)

omit [DecidableEq μ] in
/-- The degrees `j'`, `j' + 2` of the basis `1`, `t` of the representation of the wide edge are
the degrees `0`, `2` of the basis of the quotient by `(t - x_p)(t - x_q)`, raised by `j'`. -/
theorem wideDeg_eq_companionRep_deg_add {w₁ a : MvPolynomial (Option μ) ℚ}
    (h : w₁ + a * monicOutside (some : μ → Option μ) none (wideCoeff p q) = rename some w)
    {j j' : ℤ} (hj : j' = j) (x : Fin 2) :
    wideDeg j' x = (companionRep (Option.some_injective μ) notMem_range_some_iff (wideCoeff p q)
      (hasDegree_wideCoeff p q) h).deg x + j := by
  rw [companionRep_deg, hj]
  fin_cases x
  · simp [wideDeg]
  · simp [wideDeg, add_comm]

include hf₀ hk hout hkpq in
/-- The representation of the wide edge is the representation on the quotient by
`(t - x_p)(t - x_q)` after the renaming of the interface variables and the exclusion of the
incoming variable `x_{k q}` of the crossing. -/
theorem wideRep_toAlgHom_X_eq_companionRep {w₁ a : MvPolynomial (Option μ) ℚ}
    (h : w₁ + a * monicOutside (some : μ → Option μ) none (wideCoeff p q) = rename some w)
    (j' : ℤ) (i : μ) (x x' : Fin 2) :
    (wideRep p q hpq w hw j').toAlgHom (X i) x x'
      = (companionRep (Option.some_injective μ) notMem_range_some_iff (wideCoeff p q)
          (hasDegree_wideCoeff p q) h).toAlgHom
        (substOutside (crossingMiddle k f₀ p) (crossingElim p q) (rename k (X i))) x x' := by
  rw [substOutside_crossingMiddle_rename k f₀ hf₀ p q hk hout hkpq (X i),
    companionRep_wideCoeff_crossSubst_X, wideRep_toAlgHom_X]

include hf₀ hk hout hkpq in
/-- The identity representation is the representation on the quotient by `t - x_p` after the
renaming of the interface variables and the exclusion of the incoming variable `x_{k q}` of the
crossing. -/
theorem one_toAlgHom_X_eq_companionRep {w₁ a : MvPolynomial (Option μ) ℚ}
    (h : w₁ + a * monicOutside (some : μ → Option μ) none (arcCoeff p) = rename some w)
    (j' : ℤ) (i : μ) (x x' : Fin 1) :
    (MatRep.one w j').toAlgHom (X i) () ()
      = (companionRep (Option.some_injective μ) notMem_range_some_iff (arcCoeff p)
          (hasDegree_arcCoeff p) h).toAlgHom
        (substOutside (crossingMiddle k f₀ p) (crossingElim p q) (rename k (X i))) x x' := by
  rw [substOutside_crossingMiddle_rename k f₀ hf₀ p q hk hout hkpq (X i),
    companionRep_arcCoeff_crossSubst_X, MatRep.one_toAlgHom]
  show (X i • (1 : Matrix Unit Unit (MvPolynomial μ ℚ))) () ()
    = (X i • (1 : Matrix (Fin 1) (Fin 1) (MvPolynomial μ ℚ))) x x'
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, Subsingleton.elim x x',
    Matrix.one_apply_eq]

end Glue

variable [DecidableEq μ]

/-- `η¹`: gluing the resolution `Γ¹{j}` with a wide edge on top of the strands `p`, `q` is the
base change along the representation of the wide edge. -/
noncomputable def glueResolutionOneIso (k f₀ : μ → lam) (hf₀ : Function.Injective f₀) (p q : μ)
    (hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)
    (w : MvPolynomial μ ℚ) (hw : rename (Equiv.swap p q) w = w)
    (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) (k q) (k p) = rename f₀ w)
    (j j' : ℤ) (hj : j' = -1 + j) :
    glueFunctor k f₀ hf₀ hB ((resolutionOne n (f₀ p) (f₀ q) (k q) (k p)).gradingShift j)
        ⋙ toHmfAll μ n w ≅
      matBaseChangeFunctor (wideRep p q hpq w hw j') n ⋙ toHmfAll μ n w :=
  attachRowNatIso k (crossingMiddle_injective hf₀ hout)
    (notMem_range_crossingMiddle_iff hout hkpq) (hasDegree_crossingElim p q)
    (hasDegree_neg_one_mul_wideEdge n _ _ _ _) (hasDegree_X_sub_rename_crossingElim k f₀ p q n)
    (crossingRowPotential_add (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q)) hB _ _ rfl
    (-1 + j)
    (resolutionOneNormalIso _ _ (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q) j)
    (crossingWideDivision k f₀ hf₀ p q hout hkpq w hB) (wideRep p q hpq w hw j') (Equiv.refl _)
    (wideDeg_eq_companionRep_deg_add p q w _ hj)
    (wideRep_toAlgHom_X_eq_companionRep k f₀ hf₀ p q hpq hk hout hkpq w hw _ j')

/-- The components of `η¹` are classes of homomorphisms of graded factorizations. -/
theorem glueResolutionOneIso_hom_app (k f₀ : μ → lam) (hf₀ : Function.Injective f₀) (p q : μ)
    (hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)
    (w : MvPolynomial μ ℚ) (hw : rename (Equiv.swap p q) w = w)
    (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) (k q) (k p) = rename f₀ w)
    (j j' : ℤ) (hj : j' = -1 + j) (N : GradedFactorization μ n w) :
    (glueResolutionOneIso k f₀ hf₀ p q hpq hk hout hkpq w hw hB j j' hj).hom.app N
      = (toHmfAll μ n w).map (attachRowHom k (crossingMiddle_injective hf₀ hout)
        (notMem_range_crossingMiddle_iff hout hkpq) (hasDegree_crossingElim p q)
        (hasDegree_neg_one_mul_wideEdge n _ _ _ _)
        (hasDegree_X_sub_rename_crossingElim k f₀ p q n)
        (crossingRowPotential_add (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q)) hB _ _
        rfl (-1 + j)
        (resolutionOneNormalIso _ _ (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q) j)
        (crossingWideDivision k f₀ hf₀ p q hout hkpq w hB) (wideRep p q hpq w hw j')
        (Equiv.refl _) (wideDeg_eq_companionRep_deg_add p q w _ hj)
        (wideRep_toAlgHom_X_eq_companionRep k f₀ hf₀ p q hpq hk hout hkpq w hw _ j') N) :=
  attachRowNatIso_hom_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N

/-- `η⁰`: gluing the oriented resolution `Γ⁰{j}` on top of the strands `p`, `q` is the
identity, up to the grading shift. -/
noncomputable def glueResolutionZeroIso (k f₀ : μ → lam) (hf₀ : Function.Injective f₀) (p q : μ)
    (_hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)
    (w : MvPolynomial μ ℚ)
    (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) (k q) (k p) = rename f₀ w)
    (j j' : ℤ) (hj : j' = j) :
    glueFunctor k f₀ hf₀ hB ((resolutionZero n (f₀ p) (f₀ q) (k q) (k p)).gradingShift j)
        ⋙ toHmfAll μ n w ≅
      matBaseChangeFunctor (MatRep.one w j') n ⋙ toHmfAll μ n w :=
  attachRowNatIso k (crossingMiddle_injective hf₀ hout)
    (notMem_range_crossingMiddle_iff hout hkpq) (hasDegree_crossingElim p q)
    (hasDegree_neg_one_mul_wideEdge n _ _ _ _) (hasDegree_X_sub_rename_crossingElim k f₀ p q n)
    (crossingRowPotential_add (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q)) hB _ _
    (mul_assoc _ _ _) j
    (resolutionZeroNormalIso _ _ (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q) j)
    (crossingArcDivision k f₀ hf₀ p q hout hkpq w hB) (MatRep.one w j')
    (Equiv.equivPUnit (Fin 1))
    (fun (x : Fin 1) => by
      show j' = 2 * ((x : ℕ) : ℤ) + j
      rw [Fin.val_eq_zero x, hj]
      simp)
    (one_toAlgHom_X_eq_companionRep k f₀ hf₀ p q hk hout hkpq w _ j')

/-- The components of `η⁰` are classes of homomorphisms of graded factorizations. -/
theorem glueResolutionZeroIso_hom_app (k f₀ : μ → lam) (hf₀ : Function.Injective f₀) (p q : μ)
    (hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)
    (w : MvPolynomial μ ℚ)
    (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) (k q) (k p) = rename f₀ w)
    (j j' : ℤ) (hj : j' = j) (N : GradedFactorization μ n w) :
    (glueResolutionZeroIso k f₀ hf₀ p q hpq hk hout hkpq w hB j j' hj).hom.app N
      = (toHmfAll μ n w).map (attachRowHom k (crossingMiddle_injective hf₀ hout)
        (notMem_range_crossingMiddle_iff hout hkpq) (hasDegree_crossingElim p q)
        (hasDegree_neg_one_mul_wideEdge n _ _ _ _)
        (hasDegree_X_sub_rename_crossingElim k f₀ p q n)
        (crossingRowPotential_add (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q)) hB _ _
        (mul_assoc _ _ _) j
        (resolutionZeroNormalIso _ _ (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q) j)
        (crossingArcDivision k f₀ hf₀ p q hout hkpq w hB) (MatRep.one w j')
        (Equiv.equivPUnit (Fin 1))
        (fun (x : Fin 1) => by
          show j' = 2 * ((x : ℕ) : ℤ) + j
          rw [Fin.val_eq_zero x, hj]
          simp)
        (one_toAlgHom_X_eq_companionRep k f₀ hf₀ p q hk hout hkpq w _ j') N) :=
  attachRowNatIso_hom_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N

/-- Under `η⁰`, `η¹` the map `χ₀` (any parameter) is the homomorphism `1 ↦ t - x_q` of
representations. -/
theorem glueFunctorMap_chiZeroB_comp_hom (k f₀ : μ → lam) (hf₀ : Function.Injective f₀)
    (p q : μ) (hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)
    (w : MvPolynomial μ ℚ) (hw : rename (Equiv.swap p q) w = w)
    (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) (k q) (k p) = rename f₀ w) (mu : ℤ)
    (N : GradedFactorization μ n w) :
    (toHmfAll μ n w).map
          ((glueFunctorMap k f₀ hf₀ hB (chiZeroB n mu (f₀ p) (f₀ q) (k q) (k p))).app N)
        ≫ (glueResolutionOneIso k f₀ hf₀ p q hpq hk hout hkpq w hw hB (-n) (-1 + -n) rfl).hom.app N
      = (glueResolutionZeroIso k f₀ hf₀ p q hpq hk hout hkpq w hB (1 - n) (-1 + -n + 2)
            (by ring)).hom.app N
        ≫ (toHmfAll μ n w).map (matBaseChangeHom (wideUnit p q hpq w hw (-1 + -n)) N) := by
  rw [(toHmfAll_map_eq_iff _ _).2 (Homotopic.glueFunctorMap_app k f₀ hf₀ hB
    ((homotopic_chiZero n mu (f₀ p) (f₀ q) (k q) (k p)).trans
      (homotopic_chiZero n 1 (f₀ p) (f₀ q) (k q) (k p)).symm) N)]
  have h := glueFunctorMap_comp_attachRowHom k (crossingMiddle_injective hf₀ hout)
    (notMem_range_crossingMiddle_iff hout hkpq) (hasDegree_crossingElim p q)
    (hasDegree_neg_one_mul_wideEdge n _ _ _ _) (hasDegree_X_sub_rename_crossingElim k f₀ p q n)
    (crossingRowPotential_add (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q)) hB
    _ _ _ _ (mul_assoc _ _ _) rfl (1 - n) (-1 + -n) (X (f₀ p) - X (k q)) 1 _ _ _ _
    (resolutionZeroNormalIso _ _ (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q) (1 - n))
    (resolutionOneNormalIso _ _ (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q) (-n))
    (chiZeroB n 1 (f₀ p) (f₀ q) (k q) (k p))
    (chiZeroB_comp_resolutionOneNormalIso_hom _ _ (Or.inr rfl) rfl
      (X_sub_rename_crossingElim k f₀ p q))
    (crossingArcDivision k f₀ hf₀ p q hout hkpq w hB)
    (crossingWideDivision k f₀ hf₀ p q hout hkpq w hB)
    (MatRep.one w (-1 + -n + 2)) (wideRep p q hpq w hw (-1 + -n)) (Equiv.equivPUnit (Fin 1))
    (Equiv.refl _)
    (fun (x : Fin 1) => by
      show (-1 + -(n : ℤ) + 2) = 2 * ((x : ℕ) : ℤ) + (1 - n)
      rw [Fin.val_eq_zero x]
      ring)
    (wideDeg_eq_companionRep_deg_add p q w _ rfl)
    (one_toAlgHom_X_eq_companionRep k f₀ hf₀ p q hk hout hkpq w _ _)
    (wideRep_toAlgHom_X_eq_companionRep k f₀ hf₀ p q hpq hk hout hkpq w hw _ _)
    (wideUnit p q hpq w hw (-1 + -n))
    (fun x' x => by
      rw [substOutside_crossingMiddle_X_sub_X k f₀ hf₀ p q hout hkpq, wideUnit_val]
      exact (mulMatrix_arcCoeff_wideCoeff p q _ _ x' x).symm) N
  rw [glueResolutionOneIso_hom_app, glueResolutionZeroIso_hom_app]
  exact ((toHmfAll μ n w).map_comp _ _).symm.trans
    ((congrArg (toHmfAll μ n w).map h).trans ((toHmfAll μ n w).map_comp _ _))

/-- Under `η¹`, `η⁰` the map `χ₁` (any parameter) is the homomorphism `t ↦ x_p` of
representations. -/
theorem glueFunctorMap_chiOneB_comp_hom (k f₀ : μ → lam) (hf₀ : Function.Injective f₀)
    (p q : μ) (hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)
    (w : MvPolynomial μ ℚ) (hw : rename (Equiv.swap p q) w = w)
    (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) (k q) (k p) = rename f₀ w) (l : ℤ)
    (N : GradedFactorization μ n w) :
    (toHmfAll μ n w).map
          ((glueFunctorMap k f₀ hf₀ hB (chiOneB n l (f₀ p) (f₀ q) (k q) (k p))).app N)
        ≫ (glueResolutionZeroIso k f₀ hf₀ p q hpq hk hout hkpq w hB (n - 1) (-1 + n)
            (by ring)).hom.app N
      = (glueResolutionOneIso k f₀ hf₀ p q hpq hk hout hkpq w hw hB n (-1 + n) rfl).hom.app N
        ≫ (toHmfAll μ n w).map (matBaseChangeHom (wideCounit p q hpq w hw (-1 + n)) N) := by
  rw [(toHmfAll_map_eq_iff _ _).2 (Homotopic.glueFunctorMap_app k f₀ hf₀ hB
    (homotopic_chiOne n l (f₀ p) (f₀ q) (k q) (k p)) N)]
  have h := glueFunctorMap_comp_attachRowHom k (crossingMiddle_injective hf₀ hout)
    (notMem_range_crossingMiddle_iff hout hkpq) (hasDegree_crossingElim p q)
    (hasDegree_neg_one_mul_wideEdge n _ _ _ _) (hasDegree_X_sub_rename_crossingElim k f₀ p q n)
    (crossingRowPotential_add (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q)) hB
    _ _ _ _ rfl (mul_assoc _ _ _) (-1 + n) (n - 1) 1 (X (f₀ p) - X (k q)) _ _ _ _
    (resolutionOneNormalIso _ _ (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q) n)
    (resolutionZeroNormalIso _ _ (Or.inr rfl) rfl (X_sub_rename_crossingElim k f₀ p q) (n - 1))
    (chiOneB n 0 (f₀ p) (f₀ q) (k q) (k p))
    (chiOneB_comp_resolutionZeroNormalIso_hom _ _ (Or.inr rfl) rfl
      (X_sub_rename_crossingElim k f₀ p q))
    (crossingWideDivision k f₀ hf₀ p q hout hkpq w hB)
    (crossingArcDivision k f₀ hf₀ p q hout hkpq w hB)
    (wideRep p q hpq w hw (-1 + n)) (MatRep.one w (-1 + n)) (Equiv.refl _)
    (Equiv.equivPUnit (Fin 1))
    (wideDeg_eq_companionRep_deg_add p q w _ rfl)
    (fun (x : Fin 1) => by
      show (-1 + (n : ℤ)) = 2 * ((x : ℕ) : ℤ) + (n - 1)
      rw [Fin.val_eq_zero x]
      ring)
    (wideRep_toAlgHom_X_eq_companionRep k f₀ hf₀ p q hpq hk hout hkpq w hw _ _)
    (one_toAlgHom_X_eq_companionRep k f₀ hf₀ p q hk hout hkpq w _ _)
    (wideCounit p q hpq w hw (-1 + n))
    (fun x' x => by
      rw [map_one, wideCounit_val]
      exact (mulMatrix_wideCoeff_arcCoeff p q _ _ x' x).symm) N
  rw [glueResolutionOneIso_hom_app, glueResolutionZeroIso_hom_app]
  exact ((toHmfAll μ n w).map_comp _ _).symm.trans
    ((congrArg (toHmfAll μ n w).map h).trans ((toHmfAll μ n w).map_comp _ _))

end KhovanovRozansky
