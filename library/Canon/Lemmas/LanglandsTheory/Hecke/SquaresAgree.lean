import Canon.LanglandsStatement.HeckeFunctorsAct
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares
import Canon.Lemmas.SatakeTheory.TransportComparison

/-!
# The squares of Hecke operations have canonical equivalences

For a coCartesian fibration the associated functors along the two sides of a square have
composite transports over the common composite, and any two of these differ by an invertible
comparison, the canonical equivalence of the square.  Over the operations of Hecke actions this
gives the three composition laws in the form that names the equivalence.

## Main results

* `LanglandsTheory.exists_isCompositeTransport`
* `LanglandsTheory.exists_transportComparison`
* `LanglandsTheory.exists_canonicalEquivalence`
* `LanglandsTheory.exists_canonicalEquivalence_of_comp_eq`
* `LanglandsTheory.exists_canonicalEquivalence_pair`
* `LanglandsTheory.agree_diagonal`, `agree_convolve`, `agree_disjoint`, `agree_convolve_disjoint`
-/

universe u v

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
  SatakeTheory

noncomputable section

namespace LanglandsTheory

section General

variable {X S K : SSet.{u}} {p : X ⟶ S} {s t v : S _⦋0⦌}

/-- The sides of a prism over a triangle of the base lie over the sides of the triangle. -/
private theorem prism_side {ρ : K ⊗ Δ[2] ⟶ X} {x : S _⦋2⦌}
    (hρ : ρ ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm x) (i : Fin 3) :
    (K ◁ SSet.stdSimplex.δ i ≫ ρ) ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm (S.δ i x) := by
  rw [Category.assoc, hρ, whiskerLeft_snd_assoc]
  refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The component of a side of a prism is the face of the component of the prism. -/
private theorem prism_component (ρ : K ⊗ Δ[2] ⟶ X) (k : K _⦋0⦌) (i : Fin 3) :
    X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ ρ)) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ SSet.stdSimplex.δ i ≫ ρ) := by
  rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), SSet.stdSimplex.yonedaEquiv_δ_comp]

/-- The corners of a prism, read on its sides. -/
private theorem prism_corners (ρ : K ⊗ Δ[2] ⟶ X) :
    ι₀ ≫ K ◁ SSet.stdSimplex.δ 1 ≫ ρ = ι₀ ≫ K ◁ SSet.stdSimplex.δ 2 ≫ ρ ∧
      ι₁ ≫ K ◁ SSet.stdSimplex.δ 2 ≫ ρ = ι₀ ≫ K ◁ SSet.stdSimplex.δ 0 ≫ ρ ∧
      ι₁ ≫ K ◁ SSet.stdSimplex.δ 1 ≫ ρ = ι₁ ≫ K ◁ SSet.stdSimplex.δ 0 ≫ ρ := by
  simp only [← Category.assoc]
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, ι₁_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (SSet.stdSimplex.ext _ _ fun l => rfl)

/-- **Transports compose**: associated functors along two sides of a triangle have a composite
transport over the triangle. -/
theorem exists_isCompositeTransport [InnerFibration p] {f : Edge s t} {g : Edge t v}
    {e : Edge s v} (σ : Edge.CompStruct f g e)
    {P : (fibre p s : SSet.{u}) ⟶ fibre p t} {Q : (fibre p t : SSet.{u}) ⟶ fibre p v}
    (hP : IsAssociatedFunctor p f P) (hQ : IsAssociatedFunctor p g Q) :
    ∃ c, IsCompositeTransport p σ P Q c := by
  obtain ⟨h, hh, hh₀, hh₁⟩ := hP
  obtain ⟨j, hj, hj₀, hj₁⟩ := hQ
  have base : ∀ i, (fibre p s : SSet.{u}) ◁ SSet.stdSimplex.δ i ≫
      snd _ Δ[2] ≫ SSet.yonedaEquiv.symm σ.simplex =
        snd _ Δ[1] ≫ SSet.yonedaEquiv.symm (S.δ i σ.simplex) := fun i => by
    rw [whiskerLeft_snd_assoc]
    refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨τ, h₂, h₀, hτ⟩ := exists_prism_over (q := p) h (P ▷ Δ[1] ≫ j)
    (by rw [hh₁, ι₀_comp_assoc, hj₀]) _ (by rw [base, σ.d₂, hh.1])
    (by rw [base, σ.d₀, Category.assoc, hj.1, whiskerRight_snd_assoc])
  exact ⟨_, τ, h, j, hh, hh₀, hh₁, hj, hj₀, hj₁, hτ, h₂, h₀, rfl⟩

/-- A composite transport is a coCartesian transformation over the long side, from the inclusion
to the composite functor. -/
theorem isCoCartesianTransformation_of_isCompositeTransport [Quasicategory S] [InnerFibration p]
    {f : Edge s t} {g : Edge t v} {e : Edge s v} {σ : Edge.CompStruct f g e}
    {P : (fibre p s : SSet.{u}) ⟶ fibre p t} {Q : (fibre p t : SSet.{u}) ⟶ fibre p v}
    {c : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X} (hc : IsCompositeTransport p σ P Q c) :
    IsCoCartesianTransformation p e.edge c ∧ ι₀ ≫ c = (fibre p s).ι ∧
      ι₁ ≫ c = (P ≫ Q) ≫ (fibre p v).ι := by
  obtain ⟨τ, h, j, hh, hh₀, -, hj, -, hj₁, hτ, h₂, h₀, rfl⟩ := hc
  obtain ⟨hs, -, ht⟩ := prism_corners τ
  refine ⟨⟨(prism_side hτ 1).trans (by rw [σ.d₁]), fun k => ?_⟩, ?_, ?_⟩
  · have hlong := IsCoCartesianEdge.long_of_triangle (p := p) inferInstance
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ τ))
      (by rw [prism_component, h₂]; exact hh.2 k)
      (by rw [prism_component, h₀, lift_whiskerRight_assoc, const_comp]; exact hj.2 _)
    rwa [prism_component] at hlong
  · rw [hs, h₂, hh₀]
  · rw [ht, h₀, ι₁_comp_assoc, hj₁, Category.assoc]

/-- **Transports along one edge compare**: two transports along `e` from one start differ by an
invertible transformation of their ends. -/
theorem exists_transportComparison [Quasicategory S] (hp : IsCoCartesianFibration p)
    {e : Edge s v} {c c' : K ⊗ Δ[1] ⟶ X} (hc : IsCoCartesianTransformation p e.edge c)
    (hc' : IsCoCartesianTransformation p e.edge c') (h0 : ι₀ ≫ c = ι₀ ≫ c')
    {F F' : K ⟶ (fibre p v : SSet.{u})} (hF : ι₁ ≫ c = F ≫ (fibre p v).ι)
    (hF' : ι₁ ≫ c' = F' ≫ (fibre p v).ι) :
    ∃ θ, ι₀ ≫ θ = F ∧ ι₁ ≫ θ = F' ∧ IsInvertibleTransformation θ ∧
      IsTransportComparison p e c c' θ := by
  have := hp.1
  have base : ∀ i, K ◁ SSet.stdSimplex.δ i ≫
      snd _ Δ[2] ≫ SSet.yonedaEquiv.symm (S.σ 1 e.edge) =
        snd _ Δ[1] ≫ SSet.yonedaEquiv.symm (S.δ i (S.σ 1 e.edge)) := fun i => by
    rw [whiskerLeft_snd_assoc]
    refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have d₂ : S.δ 2 (S.σ 1 e.edge) = e.edge :=
    δ_comp_σ_succ_apply (S := S) (1 : Fin 2) e.edge
  have d₁ : S.δ 1 (S.σ 1 e.edge) = e.edge :=
    δ_comp_σ_self_apply (S := S) (1 : Fin 2) e.edge
  have d₀ : S.δ 0 (S.σ 1 e.edge) = S.σ 0 v :=
    (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp) e.edge).trans
      (congrArg _ e.tgt_eq)
  obtain ⟨ρ, h₂, h₁, hρ⟩ := exists_prism_of_coCartesian hp.1 c c' h0 hc.2 _
    (by rw [base, d₂, hc.1]) (by rw [base, d₁, hc'.1])
  have hw : (K ◁ SSet.stdSimplex.δ 0 ≫ ρ) ≫ p = SSet.const v := by
    rw [prism_side hρ 0, d₀, show SSet.yonedaEquiv.symm (S.σ 0 v) = (SSet.const v : Δ[1] ⟶ S) from
      (Equiv.symm_apply_eq _).2 (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => S.map φ.op v)
        (Subsingleton.elim _ _)), comp_const]
  let θ : K ⊗ Δ[1] ⟶ (fibre p v : SSet.{u}) := Subcomplex.lift _ (range_le_fibre p v _ hw)
  have hθ : θ ≫ (fibre p v).ι = K ◁ SSet.stdSimplex.δ 0 ≫ ρ := Subcomplex.lift_ι _ _
  obtain ⟨-, hm, ht⟩ := prism_corners ρ
  refine ⟨θ, ?_, ?_, fun k => ?_, ρ, hρ, h₂, hθ.symm, h₁⟩
  · rw [← cancel_mono (fibre p v).ι, Category.assoc, hθ, ← hm, h₂, hF]
  · rw [← cancel_mono (fibre p v).ι, Category.assoc, hθ, ← ht, h₁, hF']
  · refine Straightening.isInvertibleEdge_fibre hp _ ?_
    have h := IsCoCartesianEdge.second_of_triangle hp.1
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ ρ))
      (by rw [prism_component, h₂]; exact hc.2 k) (by rw [prism_component, h₁]; exact hc'.2 k)
    rw [prism_component, ← hθ, ← Category.assoc, SSet.yonedaEquiv_comp] at h
    exact h

/-- **Squares have canonical equivalences**: two composite transports over the two triangles of a
square are joined by a canonical equivalence. -/
theorem exists_canonicalEquivalence [Quasicategory S] (hp : IsCoCartesianFibration p)
    {t' : S _⦋0⦌} {f : Edge s t} {g : Edge t v} {f' : Edge s t'} {g' : Edge t' v}
    {e : Edge s v} {σ : Edge.CompStruct f g e} {σ' : Edge.CompStruct f' g' e}
    {P : (fibre p s : SSet.{u}) ⟶ fibre p t} {Q : (fibre p t : SSet.{u}) ⟶ fibre p v}
    {P' : (fibre p s : SSet.{u}) ⟶ fibre p t'} {Q' : (fibre p t' : SSet.{u}) ⟶ fibre p v}
    {d d' : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ X} (hd : IsCompositeTransport p σ P Q d)
    (hd' : IsCompositeTransport p σ' P' Q' d') :
    ∃ η : CanonicalEquivalence p σ σ', η.transport = d ∧ η.transport' = d' ∧
      η.first = P ∧ η.second = Q ∧ η.first' = P' ∧ η.second' = Q' := by
  have := hp.1
  obtain ⟨hd₁, d₀, d₁⟩ := isCoCartesianTransformation_of_isCompositeTransport hd
  obtain ⟨hd₁', d₀', d₁'⟩ := isCoCartesianTransformation_of_isCompositeTransport hd'
  obtain ⟨θ, θ₀, θ₁, hinv, hθ⟩ :=
    exists_transportComparison hp hd₁ hd₁' (d₀.trans d₀'.symm) d₁ d₁'
  exact ⟨⟨P, Q, P', Q', d, d', θ, hd, hd', θ₀, θ₁, hinv, hθ⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end General

/-- **Commutative squares**: for a coCartesian fibration over the nerve of a category a
commutative square has transports along both sides and their canonical equivalence. -/
theorem exists_canonicalEquivalence_of_comp_eq {C : Type max u v} [Category.{v} C]
    {E : SSet.{max u v}} {p : E ⟶ nerve C} (hp : IsCoCartesianFibration p) {a b b' c : C}
    {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'} {g' : b' ⟶ c} (h : f ≫ g = f' ≫ g') :
    ∃ (e : Edge _ _) (σ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) e)
      (σ' : Edge.CompStruct (nerve.edgeMk f') (nerve.edgeMk g') e),
      Nonempty (CanonicalEquivalence p σ σ') := by
  have := hp.1
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  obtain ⟨σ'⟩ := (nerve.nonempty_compStruct_iff f' g' (f ≫ g)).2 h.symm
  obtain ⟨P, hP⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk f)
  obtain ⟨Q, hQ⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk g)
  obtain ⟨P', hP'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk f')
  obtain ⟨Q', hQ'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk g')
  obtain ⟨d, hd⟩ := exists_isCompositeTransport σ hP hQ
  obtain ⟨d', hd'⟩ := exists_isCompositeTransport σ' hP' hQ'
  obtain ⟨η, -⟩ := exists_canonicalEquivalence hp hd hd'
  exact ⟨_, σ, σ', ⟨η⟩⟩

/-- **Squares with one first side**: for a coCartesian fibration over the nerve of a category, two
commutative squares with the same first side have canonical equivalences with the same first
functor. -/
theorem exists_canonicalEquivalence_pair {C : Type max u v} [Category.{v} C]
    {E : SSet.{max u v}} {p : E ⟶ nerve C} (hp : IsCoCartesianFibration p) {a b b' c b'' c' : C}
    {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'} {g' : b' ⟶ c} (h : f ≫ g = f' ≫ g')
    {g₂ : b ⟶ c'} {f'' : a ⟶ b''} {g'' : b'' ⟶ c'} (h₂ : f ≫ g₂ = f'' ≫ g'') :
    ∃ (e : Edge _ _) (σ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) e)
      (σ' : Edge.CompStruct (nerve.edgeMk f') (nerve.edgeMk g') e) (e₂ : Edge _ _)
      (τ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g₂) e₂)
      (τ' : Edge.CompStruct (nerve.edgeMk f'') (nerve.edgeMk g'') e₂)
      (η : CanonicalEquivalence p σ σ') (η₂ : CanonicalEquivalence p τ τ'),
      η.first = η₂.first := by
  have := hp.1
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  obtain ⟨σ'⟩ := (nerve.nonempty_compStruct_iff f' g' (f ≫ g)).2 h.symm
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff f g₂ (f ≫ g₂)).2 rfl
  obtain ⟨τ'⟩ := (nerve.nonempty_compStruct_iff f'' g'' (f ≫ g₂)).2 h₂.symm
  have ex {a b : C} (f : a ⟶ b) :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk f)
  obtain ⟨P, hP⟩ := ex f
  obtain ⟨Q, hQ⟩ := ex g
  obtain ⟨P', hP'⟩ := ex f'
  obtain ⟨Q', hQ'⟩ := ex g'
  obtain ⟨Q₂, hQ₂⟩ := ex g₂
  obtain ⟨P'', hP''⟩ := ex f''
  obtain ⟨Q'', hQ''⟩ := ex g''
  obtain ⟨d, hd⟩ := exists_isCompositeTransport σ hP hQ
  obtain ⟨d', hd'⟩ := exists_isCompositeTransport σ' hP' hQ'
  obtain ⟨d₂, hd₂⟩ := exists_isCompositeTransport τ hP hQ₂
  obtain ⟨d₂', hd₂'⟩ := exists_isCompositeTransport τ' hP'' hQ''
  obtain ⟨η, -, -, h₁, -⟩ := exists_canonicalEquivalence hp hd hd'
  obtain ⟨η₂, -, -, h₂', -⟩ := exists_canonicalEquivalence hp hd₂ hd₂'
  exact ⟨_, σ, σ', _, τ, τ', η, η₂, h₁.trans h₂'.symm⟩

open LanglandsStatement LanglandsStatement.HeckeActionOperad

variable {E : SSet.{u + 1}} {p : E ⟶ nerve HeckeActionOperad.{u + 1}}

/-- In an action, restricting along a diagonal before and after acting agree by the canonical
equivalence. -/
theorem agree_diagonal (hp : IsCoCartesianFibration p) {n m : ℕ}
    (q : Fin (n + 1) → Fin (m + 1)) (hq : Function.Surjective q) :
    ∃ (e : Edge _ _)
      (σ : Edge.CompStruct (nerve.edgeMk (heckeMap n)) (nerve.edgeMk (moduleDiagonal q)) e)
      (σ' : Edge.CompStruct (nerve.edgeMk (colourDiagonal q hq)) (nerve.edgeMk (heckeMap m)) e),
      Nonempty (CanonicalEquivalence p σ σ') :=
  exists_canonicalEquivalence_of_comp_eq hp (LanglandsSpectral.heckeMap_comp_moduleDiagonal q hq)

/-- In an action, acting by a convolution and acting in turn agree by the canonical equivalence. -/
theorem agree_convolve (hp : IsCoCartesianFibration p) (n m : ℕ) :
    ∃ (e : Edge _ _)
      (σ : Edge.CompStruct (nerve.edgeMk (convolveMap n m)) (nerve.edgeMk (heckeMap (n + m + 1))) e)
      (σ' : Edge.CompStruct (nerve.edgeMk (actFirstMap n m)) (nerve.edgeMk (actSecondMap n m)) e),
      Nonempty (CanonicalEquivalence p σ σ') :=
  exists_canonicalEquivalence_of_comp_eq hp (LanglandsSpectral.convolveMap_comp_heckeMap n m)

/-- In an action, convolution on the disjoint locus agrees with the exterior product by the
canonical equivalence. -/
theorem agree_disjoint (hp : IsCoCartesianFibration p) (n m : ℕ) :
    ∃ (e : Edge _ _)
      (σ : Edge.CompStruct (nerve.edgeMk (convolveMap n m)) (nerve.edgeMk (disjointMap n m)) e)
      (σ' : Edge.CompStruct (nerve.edgeMk (exteriorMap n m)) (nerve.edgeMk (𝟙 (disjointObject n m))) e),
      Nonempty (CanonicalEquivalence p σ σ') :=
  exists_canonicalEquivalence_of_comp_eq hp (LanglandsSpectral.convolveMap_comp_disjointMap n m)

/-- In an action, acting by a convolution and acting in turn, and restricting that convolution to
the disjoint locus and the exterior product, agree by canonical equivalences with one functor of
convolution. -/
theorem agree_convolve_disjoint (hp : IsCoCartesianFibration p) (n m : ℕ) :
    ∃ (e : Edge _ _)
      (σ : Edge.CompStruct (nerve.edgeMk (convolveMap n m)) (nerve.edgeMk (heckeMap (n + m + 1))) e)
      (σ' : Edge.CompStruct (nerve.edgeMk (actFirstMap n m)) (nerve.edgeMk (actSecondMap n m)) e)
      (e₂ : Edge _ _)
      (τ : Edge.CompStruct (nerve.edgeMk (convolveMap n m)) (nerve.edgeMk (disjointMap n m)) e₂)
      (τ' : Edge.CompStruct (nerve.edgeMk (exteriorMap n m)) (nerve.edgeMk (𝟙 (disjointObject n m))) e₂)
      (η : CanonicalEquivalence p σ σ') (η₂ : CanonicalEquivalence p τ τ'), η.first = η₂.first :=
  exists_canonicalEquivalence_pair hp (LanglandsSpectral.convolveMap_comp_heckeMap n m)
    (LanglandsSpectral.convolveMap_comp_disjointMap n m)

end LanglandsTheory

end
