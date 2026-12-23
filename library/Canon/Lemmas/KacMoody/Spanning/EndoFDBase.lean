/-
The finiteness properties of the 2-morphisms from a word `F_b E_x` to the identity in the
2-category of Khovanov and Lauda, from the spanning by normal forms.
-/
import Canon.Lemmas.KacMoody.Spanning.EndoFD
import Canon.Lemmas.KacMoody.HalfLift
import Canon.Lemmas.KacMoody.HalfKLRGraded

/-!
# Finiteness of the 2-morphisms from `F_b E_x` to an identity 1-morphism

Assume that every 2-morphism of the 2-category `U` of Khovanov and Lauda from a word `F_b E_x`
to the empty word is a combination of normal forms (`KacMoody.Spanning.Star`): dots and
crossings on `E_x`, then the nested caps, then bubbles at the empty word. Then the graded space
of these 2-morphisms has the two finiteness properties `KacMoody.U.EndoFD`
(`KacMoody.U.endoFD_normallyOrdered_of_star`).

The proof reads the normal forms as composites of 2-morphisms. An operator of the calculus of
`Canon.Lemmas.KacMoody.Calc` *acts by* a 2-morphism `τ` from `x` to `y`
(`PresentedBicategory.ActsOn`) when it sends a family concentrated at `y` to the family
concentrated at `x` of the composites with `τ`. The operators of dots and crossings on `E_x`
behind `F_b` act by the lifts of the arrows of Rouquier's category `B`
(`KacMoody.Spanning.posLift`, `KacMoody.Spanning.PosOp.exists_actsOn`), whose homogeneous parts
are finitely generated and vanish in low degrees; the nested caps act by one homogeneous
2-morphism (`KacMoody.Spanning.exists_actsOn_capsOp`); a polynomial in the bubbles at the empty
word acts by an endomorphism of the identity that is a scalar up to endomorphisms of positive
degree (`KacMoody.Spanning.exists_actsOn_of_mem_adjoin_farBub`), because the bubbles of negative
degree vanish and those of degree zero are scalars.
-/

universe u v w u₁ u₂ u₃ u₄

open CategoryTheory PresentedBicategory

namespace CategoryTheory.Bicategory

/-- In a bicategory, an endomorphism `π` of an identity 1-morphism, written next to a
1-morphism `w` and followed by a 2-morphism `η` from `w` to the identity, is `η` followed by
`π`: the interchange law. -/
theorem leftUnitor_inv_whiskerRight_leftUnitor_hom_comp {B : Type*} [Bicategory B] {a : B}
    {w : a ⟶ a} (π : 𝟙 a ⟶ 𝟙 a) (η : w ⟶ 𝟙 a) :
    (λ_ w).inv ≫ π ▷ w ≫ (λ_ w).hom ≫ η = η ≫ π := by
  rw [← leftUnitor_naturality η, ← Category.assoc (π ▷ w), ← whisker_exchange, Category.assoc,
    unitors_equal, rightUnitor_naturality, ← unitors_equal, ← Category.assoc (𝟙 a ◁ η),
    leftUnitor_naturality, Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Bicategory

namespace PresentedBicategory

section Acts

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {a : X}

/-- `ActsOn T x y τ`: on the families of 2-morphisms concentrated in the entries at the word
`y`, the operator `T` is the composition with the 2-morphism `τ` from `x` to `y`: the result is
concentrated in the entries at `x`, and its entry at `(x, z)` is the composite of `τ` with the
entry at `(y, z)`. -/
def ActsOn (T : Module.End k (Fam k act reg dom cod R a)) (x y : List L)
    (τ : Hom₂ k act reg dom cod R a x y) : Prop :=
  ∀ g : Fam k act reg dom cod R a, wordProj k act reg dom cod R a y g = g →
    wordProj k act reg dom cod R a x (T g) = T g ∧ ∀ z, T g x z = Hom₂.comp τ (g y z)

/-- A product of operators acts by the composite of the 2-morphisms. -/
theorem ActsOn.mul {T₁ T₂ : Module.End k (Fam k act reg dom cod R a)} {x y z : List L}
    {τ₁ : Hom₂ k act reg dom cod R a x y} {τ₂ : Hom₂ k act reg dom cod R a y z}
    (h₁ : ActsOn T₁ x y τ₁) (h₂ : ActsOn T₂ y z τ₂) :
    ActsOn (T₁ * T₂) x z (Hom₂.comp τ₁ τ₂) := by
  intro g hg
  obtain ⟨p₂, e₂⟩ := h₂ g hg
  obtain ⟨p₁, e₁⟩ := h₁ (T₂ g) p₂
  refine ⟨p₁, fun w => ?_⟩
  rw [Module.End.mul_apply, e₁, e₂, Hom₂.comp_assoc]

/-- A sum of operators acts by the sum of the 2-morphisms. -/
theorem ActsOn.add {T T' : Module.End k (Fam k act reg dom cod R a)} {x y : List L}
    {τ τ' : Hom₂ k act reg dom cod R a x y} (h : ActsOn T x y τ) (h' : ActsOn T' x y τ') :
    ActsOn (T + T') x y (τ + τ') := by
  intro g hg
  obtain ⟨p, e⟩ := h g hg
  obtain ⟨p', e'⟩ := h' g hg
  refine ⟨?_, fun w => ?_⟩
  · rw [LinearMap.add_apply, map_add, p, p']
  · rw [Hom₂.add_comp, ← e, ← e']
    rfl

/-- A multiple of an operator acts by the multiple of the 2-morphism. -/
theorem ActsOn.smul {T : Module.End k (Fam k act reg dom cod R a)} {x y : List L}
    {τ : Hom₂ k act reg dom cod R a x y} (r : k) (h : ActsOn T x y τ) :
    ActsOn (r • T) x y (r • τ) := by
  intro g hg
  obtain ⟨p, e⟩ := h g hg
  refine ⟨?_, fun w => ?_⟩
  · rw [LinearMap.smul_apply, map_smul, p]
  · rw [Hom₂.smul_comp, ← e]
    rfl

/-- The zero operator acts by the zero 2-morphism. -/
theorem actsOn_zero (x y : List L) :
    ActsOn (0 : Module.End k (Fam k act reg dom cod R a)) x y 0 := by
  intro g _
  refine ⟨?_, fun w => ?_⟩
  · rw [LinearMap.zero_apply, map_zero]
  · rw [Hom₂.zero_comp]
    rfl

/-- The identity operator acts by the identity 2-morphism. -/
theorem actsOn_one (x : List L) :
    ActsOn (1 : Module.End k (Fam k act reg dom cod R a)) x x (Hom₂.one R a x) := by
  intro g hg
  exact ⟨hg, fun w => (Hom₂.one_comp _).symm⟩

/-- A scalar operator acts by the multiple of the identity 2-morphism. -/
theorem actsOn_algebraMap (r : k) (x : List L) :
    ActsOn (algebraMap k (Module.End k (Fam k act reg dom cod R a)) r) x x
      (r • Hom₂.one R a x) := by
  have e : algebraMap k (Module.End k (Fam k act reg dom cod R a)) r = r • 1 :=
    Algebra.algebraMap_eq_smul_one r
  rw [e]
  exact (actsOn_one x).smul r

/-- The projection onto the entries at a word acts by the identity 2-morphism. -/
theorem actsOn_wordProj (x : List L) :
    ActsOn (wordProj k act reg dom cod R a x) x x (Hom₂.one R a x) := by
  intro g _
  refine ⟨wordProj_wordProj _ _ _, fun w => ?_⟩
  rw [wordProj_apply_self, Hom₂.one_comp]

/-- The operator of a span of diagrams from `x` to `y` acts by the class of the span, as soon
as its results are concentrated in the entries at `x`. -/
theorem actsOn_of_rep {T : Module.End k (Fam k act reg dom cod R a)} {m : PreCell k L G}
    {x y : List L} (hm : m ∈ cells k act reg dom cod a x y)
    (hT : T = rep k act reg dom cod R a m)
    (hproj : ∀ g, wordProj k act reg dom cod R a x (T g) = T g) :
    ActsOn T x y (Hom₂.mk R m hm) := by
  intro g _
  refine ⟨hproj g, fun w => ?_⟩
  rw [hT, rep_apply_of_mem_cells hm]

end Acts

namespace Hom₂

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  (gdeg : G → ℤ) (R : X → List L → List L → Set (PreCell k L G))

/-- The 2-morphisms from `x` to `y` that are sums of homogeneous 2-morphisms of degrees at
least `N`. -/
def degreeGE (a : X) (x y : List L) (N : ℤ) : Submodule k (Hom₂ k act reg dom cod R a x y) :=
  Submodule.span k {f | ∃ n, N ≤ n ∧ f ∈ degree gdeg R a x y n}

variable {gdeg R} {a : X} {x y z : List L}

/-- A homogeneous 2-morphism of degree at least `N` is a sum of homogeneous 2-morphisms of
degrees at least `N`. -/
theorem mem_degreeGE_of_mem_degree {f : Hom₂ k act reg dom cod R a x y} {N n : ℤ} (hn : N ≤ n)
    (hf : f ∈ degree gdeg R a x y n) : f ∈ degreeGE gdeg R a x y N :=
  Submodule.subset_span ⟨n, hn, hf⟩

/-- Composition with a homogeneous 2-morphism of degree `d` on the right raises the lower
bound of the degrees by `d`. -/
theorem comp_mem_degreeGE {f : Hom₂ k act reg dom cod R a x y}
    {g : Hom₂ k act reg dom cod R a y z} {N d : ℤ} (hf : f ∈ degreeGE gdeg R a x y N)
    (hg : g ∈ degree gdeg R a y z d) : comp f g ∈ degreeGE gdeg R a x z (N + d) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, hn, hf⟩ := hf
    exact mem_degreeGE_of_mem_degree (by omega) (comp_mem_degree hf hg)
  | zero =>
    rw [zero_comp]
    exact zero_mem _
  | add f f' _ _ ih ih' =>
    rw [add_comp]
    exact add_mem ih ih'
  | smul r f _ ih =>
    rw [smul_comp]
    exact Submodule.smul_mem _ r ih

/-- The lower bound of the degrees can be lowered. -/
theorem degreeGE_anti {N N' : ℤ} (h : N ≤ N') :
    (degreeGE gdeg R a x y N' : Submodule k (Hom₂ k act reg dom cod R a x y)) ≤
      degreeGE gdeg R a x y N :=
  Submodule.span_mono fun _ ⟨n, hn, hf⟩ => ⟨n, h.trans hn, hf⟩

variable (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
  ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)

/-- The homogeneous component of degree `n` of a sum of homogeneous 2-morphisms of degrees at
least `N > n` is zero. -/
theorem proj_eq_zero_of_mem_degreeGE {f : Hom₂ k act reg dom cod R a x y} {N n : ℤ}
    (hf : f ∈ degreeGE gdeg R a x y N) (hn : n < N) : proj gdeg hR a x y n f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n', hn', hf'⟩ := hf
    rw [proj_of_mem_degree hR hf', if_neg (by omega)]
  | zero => exact map_zero _
  | add f f' _ _ ih ih' => rw [map_add, ih, ih', add_zero]
  | smul r f _ ih => rw [map_smul, ih, smul_zero]

include hR in
/-- A homogeneous 2-morphism of degree `n` that is a sum of homogeneous 2-morphisms of degrees
at least `N > n` is zero. -/
theorem eq_zero_of_mem_degree_of_mem_degreeGE {f : Hom₂ k act reg dom cod R a x y} {N n : ℤ}
    (hf : f ∈ degree gdeg R a x y n) (hf' : f ∈ degreeGE gdeg R a x y N) (hn : n < N) :
    f = 0 := by
  have h0 := proj_eq_zero_of_mem_degreeGE hR hf' hn
  rw [proj_of_mem_degree hR hf, if_pos rfl] at h0
  exact h0

/-- The homogeneous component of degree `n` of the composite with a homogeneous 2-morphism of
degree `d` on the right is the composite of the component of degree `n - d`. -/
theorem proj_comp (f : Hom₂ k act reg dom cod R a x y) {g : Hom₂ k act reg dom cod R a y z}
    {d : ℤ} (hg : g ∈ degree gdeg R a y z d) (n : ℤ) :
    proj gdeg hR a x z n (comp f g) = comp (proj gdeg hR a x y (n - d) f) g := by
  have hf : f ∈ ⨆ n, degree gdeg R a x y n := by
    rw [iSup_degree]
    exact Submodule.mem_top
  induction hf using Submodule.iSup_induction' with
  | mem m f hf =>
    rw [proj_of_mem_degree hR (comp_mem_degree hf hg), proj_of_mem_degree hR hf]
    by_cases h : n = m + d
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), zero_comp]
  | zero => rw [zero_comp, map_zero, map_zero, zero_comp]
  | add f f' _ _ ih ih' => rw [add_comp, map_add, map_add, add_comp, ih, ih']

variable (gdeg R) in
/-- The subgroup of the 2-morphisms from `x` to the empty word generated by the composites
`η ≫ π` with `π` an endomorphism of positive degree of the empty word. -/
def posIdeal (a : X) (x : List L) : AddSubgroup (Hom₂ k act reg dom cod R a x []) :=
  AddSubgroup.closure {z | ∃ (m : ℤ) (π : Hom₂ k act reg dom cod R a [] [])
    (η : Hom₂ k act reg dom cod R a x []), 0 < m ∧ π ∈ degree gdeg R a [] [] m ∧ z = comp η π}

/-- The subgroup generated by the composites with endomorphisms of positive degree is stable
under the scalars. -/
theorem smul_mem_posIdeal (r : k) {f : Hom₂ k act reg dom cod R a x []}
    (hf : f ∈ posIdeal gdeg R a x) : r • f ∈ posIdeal gdeg R a x := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨m, π, η, hm, hπ, rfl⟩ := hf
    exact AddSubgroup.subset_closure ⟨m, π, r • η, hm, hπ, (smul_comp r η π).symm⟩
  | zero =>
    rw [smul_zero]
    exact zero_mem _
  | add f f' _ _ ih ih' =>
    rw [smul_add]
    exact add_mem ih ih'
  | neg f _ ih =>
    rw [smul_neg]
    exact neg_mem ih

include hR in
/-- The homogeneous components of an element of the subgroup generated by the composites with
endomorphisms of positive degree lie in this subgroup. -/
theorem proj_mem_posIdeal {f : Hom₂ k act reg dom cod R a x []}
    (hf : f ∈ posIdeal gdeg R a x) (n : ℤ) : proj gdeg hR a x [] n f ∈ posIdeal gdeg R a x := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨m, π, η, hm, hπ, rfl⟩ := hf
    rw [proj_comp hR η hπ]
    exact AddSubgroup.subset_closure ⟨m, π, _, hm, hπ, rfl⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add f f' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | neg f _ ih =>
    rw [map_neg]
    exact neg_mem ih

variable (gdeg R) in
/-- An endomorphism `β` of the empty word is a scalar up to endomorphisms of positive degree,
in the form used for composites: every composite `η ≫ β` is a multiple of `η` up to the
subgroup generated by the composites with endomorphisms of positive degree, and composition
with `β` does not lower the degrees. -/
structure IsScalarModPos (a : X) (β : Hom₂ k act reg dom cod R a [] []) : Prop where
  /-- Composition with `β` is the multiplication by a scalar, up to composites with
  endomorphisms of positive degree. -/
  scalar : ∃ r : k, ∀ (x : List L) (η : Hom₂ k act reg dom cod R a x []),
    comp η β - r • η ∈ posIdeal gdeg R a x
  /-- Composition with `β` does not lower the degrees. -/
  degreeGE : ∀ (x : List L) (N : ℤ) (η : Hom₂ k act reg dom cod R a x []),
    η ∈ degreeGE gdeg R a x [] N → comp η β ∈ Hom₂.degreeGE gdeg R a x [] N

/-- A multiple of the identity is a scalar. -/
theorem isScalarModPos_smul_one (r : k) :
    IsScalarModPos gdeg R a
      (r • one (act := act) (reg := reg) (dom := dom) (cod := cod) R a []) := by
  refine ⟨⟨r, fun x η => ?_⟩, fun x N η hη => ?_⟩
  · rw [comp_smul, comp_one, sub_self]
    exact zero_mem _
  · rw [comp_smul, comp_one]
    exact Submodule.smul_mem _ r hη

/-- The zero endomorphism is a scalar. -/
theorem isScalarModPos_zero :
    IsScalarModPos gdeg R a (0 : Hom₂ k act reg dom cod R a [] []) := by
  have h := isScalarModPos_smul_one (gdeg := gdeg) (R := R) (a := a) (act := act) (reg := reg)
    (dom := dom) (cod := cod) (0 : k)
  rwa [zero_smul] at h

/-- An endomorphism of positive degree is a scalar up to endomorphisms of positive degree. -/
theorem isScalarModPos_of_mem_degree {β : Hom₂ k act reg dom cod R a [] []} {m : ℤ}
    (hm : 0 < m) (hβ : β ∈ degree gdeg R a [] [] m) : IsScalarModPos gdeg R a β := by
  refine ⟨⟨0, fun x η => ?_⟩, fun x N η hη => ?_⟩
  · rw [zero_smul, sub_zero]
    exact AddSubgroup.subset_closure ⟨m, β, η, hm, hβ, rfl⟩
  · exact degreeGE_anti (by omega) (comp_mem_degreeGE hη hβ)

/-- A sum of scalars up to endomorphisms of positive degree is one. -/
theorem IsScalarModPos.add {β β' : Hom₂ k act reg dom cod R a [] []}
    (h : IsScalarModPos gdeg R a β) (h' : IsScalarModPos gdeg R a β') :
    IsScalarModPos gdeg R a (β + β') := by
  obtain ⟨r, hr⟩ := h.scalar
  obtain ⟨r', hr'⟩ := h'.scalar
  refine ⟨⟨r + r', fun x η => ?_⟩, fun x N η hη => ?_⟩
  · have e : comp η (β + β') - (r + r') • η = (comp η β - r • η) + (comp η β' - r' • η) := by
      rw [comp_add, add_smul]
      abel
    rw [e]
    exact add_mem (hr x η) (hr' x η)
  · rw [comp_add]
    exact add_mem (h.degreeGE x N η hη) (h'.degreeGE x N η hη)

/-- A composite of scalars up to endomorphisms of positive degree is one. -/
theorem IsScalarModPos.comp {β β' : Hom₂ k act reg dom cod R a [] []}
    (h : IsScalarModPos gdeg R a β) (h' : IsScalarModPos gdeg R a β') :
    IsScalarModPos gdeg R a (Hom₂.comp β β') := by
  obtain ⟨r, hr⟩ := h.scalar
  obtain ⟨r', hr'⟩ := h'.scalar
  refine ⟨⟨r' * r, fun x η => ?_⟩, fun x N η hη => ?_⟩
  · have e : Hom₂.comp η (Hom₂.comp β β') - (r' * r) • η =
        (Hom₂.comp (Hom₂.comp η β) β' - r' • Hom₂.comp η β) + r' • (Hom₂.comp η β - r • η) := by
      rw [← comp_assoc, smul_sub, mul_smul]
      abel
    rw [e]
    exact add_mem (hr' x _) (smul_mem_posIdeal r' (hr x η))
  · rw [← comp_assoc]
    exact h'.degreeGE x N _ (h.degreeGE x N η hη)

end Hom₂

end PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The family whose only nonzero entry is the identity of the empty word is concentrated in
the entries at the empty word. -/
theorem wordProj_seed (a : X) :
    PresentedBicategory.wordProj k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      R a [] (seed k α R a) = seed k α R a :=
  wordProj_wordProj _ _ _

/-- The entry at the empty word of the family `seed a` is the identity. -/
theorem seed_nil_nil (a : X) : seed k α R a [] [] = Hom₂.one R a [] :=
  (wordProj_apply_self _ _ _ _).trans (idFam_self a [])

/-- An operator that acts by `β` on the families concentrated at the empty word sends the
family `seed a` to a family whose entry at the empty word is `β`. -/
theorem _root_.PresentedBicategory.ActsOn.apply_seed {a : X}
    {T : Module.End k (UFam k α R a)} {x : List (Letter I)}
    {τ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a x []}
    (hT : ActsOn T x [] τ) : T (seed k α R a) x [] = τ := by
  rw [(hT _ (wordProj_seed a)).2, seed_nil_nil, Hom₂.comp_one]

/-- The word `E_x` behind a word, with the empty word written after it. -/
theorem append_upWord_nil (ul : List (Letter I)) (x : List I) :
    ul.reverse ++ upWord x ++ [] = ul.reverse ++ Eword x :=
  List.append_nil _

section PosLift

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

/-- The 2-morphism, over the base weight `a`, of an arrow of Rouquier's category `B` from the
word `x` to the word `y`, drawn on the strands `E_x` behind the word `ul.reverse`. -/
noncomputable def posLift (a : X) (ul : List (Letter I)) (x y : List I) :
    HalfHom Q x y →ₗ[k]
      Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (ul.reverse ++ Eword x) (ul.reverse ++ Eword y) where
  toFun t := Hom₂.whisker ul.reverse [] (wordAct_nil a) (append_upWord_nil ul x)
    (append_upWord_nil ul y)
    (upHom₂ (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hQ0 hQs hR a x y t)
  map_add' t t' := by rw [map_add, Hom₂.whisker_add]
  map_smul' r t := by
    rw [map_smul, Hom₂.whisker_smul]
    rfl

/-- The lift of the class of a span of diagrams of `B` is the class of its lift with the word
`ul.reverse` written before. -/
theorem posLift_mk (a : X) (ul : List (Letter I)) {x y : List I} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) :
    posLift hQ0 hQs hR a ul x y (Hom₂.mk _ m hm) =
      Hom₂.mk R (whisk k ul.reverse [] (halfUp k α a m))
        (Hom₂.whisk_mem_cells_of_eq ul.reverse [] (wordAct_nil a) (append_upWord_nil ul x)
          (append_upWord_nil ul y) (halfUp_mem_cells a hm)) :=
  rfl

/-- The lift of an identity is the identity. -/
theorem posLift_one (a : X) (ul : List (Letter I)) (x : List I) :
    posLift hQ0 hQs hR a ul x x (Hom₂.one _ () x) = Hom₂.one R a (ul.reverse ++ Eword x) :=
  (posLift_mk hQ0 hQs hR a ul (one_mem_cells () x)).trans
    (Hom₂.mk_congr (by rw [map_one, map_one]))

/-- The lift of a composite is the composite of the lifts. -/
theorem posLift_comp (a : X) (ul : List (Letter I)) {x y z : List I} (t : HalfHom Q x y)
    (t' : HalfHom Q y z) :
    posLift hQ0 hQs hR a ul x z (Hom₂.comp t t') =
      Hom₂.comp (posLift hQ0 hQs hR a ul x y t) (posLift hQ0 hQs hR a ul y z t') := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk t
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk t'
  rw [Hom₂.comp_mk, posLift_mk, posLift_mk, posLift_mk, Hom₂.comp_mk]
  exact Hom₂.mk_congr (by rw [map_mul, map_mul])

/-- The lift of a homogeneous arrow of `B` is homogeneous of the same degree. -/
theorem posLift_mem_degree (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ) (a : X)
    (ul : List (Letter I)) {x y : List I} {t : HalfHom Q x y} {n : ℤ}
    (ht : t ∈ halfDegree Q C.pairing x y n) :
    posLift hQ0 hQs hR a ul x y t ∈
      Hom₂.degree (Gen.deg C h (leftDeg C h)) R a (ul.reverse ++ Eword x)
        (ul.reverse ++ Eword y) n :=
  Hom₂.whisker_mem_degree ul.reverse [] (wordAct_nil a) (append_upWord_nil ul x)
    (append_upWord_nil ul y) (upHom₂_mem_degree hQ0 hQs hR C h (leftDeg C h) a ht)

/-- A dot of `B` between the words `x₁` and `x₂` is a diagram from `x₁ ++ i :: x₂` to
itself. -/
theorem halfDot_mem_cells' (x₁ : List I) (i : I) (x₂ : List I) :
    halfDot k x₁ i x₂ ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () (x₁ ++ i :: x₂) (x₁ ++ i :: x₂) := by
  simpa using halfDot_mem_cells (k := k) x₁ i x₂

/-- A crossing of `B` between the words `x₁` and `x₂` is a diagram from `x₁ ++ i :: j :: x₂`
to `x₁ ++ j :: i :: x₂`. -/
theorem halfCross_mem_cells' (x₁ : List I) (i j : I) (x₂ : List I) :
    halfCross k x₁ i j x₂ ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () (x₁ ++ i :: j :: x₂) (x₁ ++ j :: i :: x₂) := by
  simpa using halfCross_mem_cells (k := k) x₁ i j x₂

/-- The operator of a dot on a strand of `E_x` behind the word `ul.reverse` acts by the lift
of the dot of `B`. -/
theorem actsOn_Zdot (a : X) (ul : List (Letter I)) (x₁ : List I) (i : I) (x₂ : List I) :
    ActsOn (Zdot a ((Eword x₁).reverse ++ ul) i (Eword x₂) : Module.End k (UFam k α R a))
      (ul.reverse ++ Eword (x₁ ++ i :: x₂)) (ul.reverse ++ Eword (x₁ ++ i :: x₂))
      (posLift hQ0 hQs hR a ul _ _
        (Hom₂.mk _ (halfDot k x₁ i x₂) (halfDot_mem_cells' x₁ i x₂))) := by
  rw [posLift_mk]
  refine actsOn_of_rep _ ?_ fun g => P_Zdot a _ ul i _ _ (by simp [Eword]) g
  rw [halfUp_halfDot, rep_whisk_gen k α a a ul.reverse [] (upWord x₁) (upWord x₂) (Gen.dot i) rfl,
    List.reverse_reverse, List.append_nil]
  rfl

/-- The operator of a crossing of two strands of `E_x` behind the word `ul.reverse` acts by
the lift of the crossing of `B`. -/
theorem actsOn_Zcross (a : X) (ul : List (Letter I)) (x₁ : List I) (i j : I) (x₂ : List I) :
    ActsOn (Zcross a ((Eword x₁).reverse ++ ul) i j (Eword x₂) : Module.End k (UFam k α R a))
      (ul.reverse ++ Eword (x₁ ++ i :: j :: x₂)) (ul.reverse ++ Eword (x₁ ++ j :: i :: x₂))
      (posLift hQ0 hQs hR a ul _ _
        (Hom₂.mk _ (halfCross k x₁ i j x₂) (halfCross_mem_cells' x₁ i j x₂))) := by
  rw [posLift_mk]
  refine actsOn_of_rep _ ?_ fun g => P_Zcross a _ ul i j _ _ (by simp [Eword]) g
  rw [halfUp_halfCross,
    rep_whisk_gen k α a a ul.reverse [] (upWord x₁) (upWord x₂) (Gen.cross i j) rfl,
    List.reverse_reverse, List.append_nil]
  rfl

/-- A combination of composites of dots and crossings from `E_x` to `E_y` behind the word
`ul.reverse` acts by the lift of an arrow of `B` from `x` to `y`. -/
theorem PosOp.exists_actsOn {a : X} {ul : List (Letter I)} {x y : List I}
    {T : Module.End k (UFam k α R a)} (hT : PosOp a ul x y T) :
    ∃ t : HalfHom Q x y, ActsOn T (ul.reverse ++ Eword x) (ul.reverse ++ Eword y)
      (posLift hQ0 hQs hR a ul x y t) := by
  induction hT with
  | id x =>
    refine ⟨Hom₂.one _ () x, ?_⟩
    rw [posLift_one]
    exact actsOn_wordProj _
  | dot x₁ i x₂ y T _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨Hom₂.comp (Hom₂.mk _ (halfDot k x₁ i x₂) (halfDot_mem_cells' x₁ i x₂)) t, ?_⟩
    rw [posLift_comp]
    exact (actsOn_Zdot hQ0 hQs hR a ul x₁ i x₂).mul ht
  | cross x₁ i j x₂ y T _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨Hom₂.comp (Hom₂.mk _ (halfCross k x₁ i j x₂) (halfCross_mem_cells' x₁ i j x₂)) t, ?_⟩
    rw [posLift_comp]
    exact (actsOn_Zcross hQ0 hQs hR a ul x₁ i j x₂).mul ht
  | add x y T T' _ _ ih ih' =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := ih'
    refine ⟨t + t', ?_⟩
    rw [map_add]
    exact ht.add ht'
  | smul x y r T _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨r • t, ?_⟩
    rw [map_smul]
    exact ht.smul r
  | zero x y =>
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact actsOn_zero _ _

/-- If the arrows of `B` from `x` to `y` vanish in the degrees below `D`, the lift of an arrow
is a sum of homogeneous 2-morphisms of degrees at least `D`. -/
theorem posLift_mem_degreeGE (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ) (a : X)
    (ul : List (Letter I)) {x y : List I} {D : ℤ}
    (hD : ∀ n < D, halfDegree Q C.pairing x y n = ⊥) (t : HalfHom Q x y) :
    posLift hQ0 hQs hR a ul x y t ∈
      Hom₂.degreeGE (Gen.deg C h (leftDeg C h)) R a (ul.reverse ++ Eword x)
        (ul.reverse ++ Eword y) D := by
  have ht : t ∈ ⨆ n, halfDegree Q C.pairing x y n := by
    rw [Hom₂.iSup_degree]
    exact Submodule.mem_top
  induction ht using Submodule.iSup_induction' with
  | mem n t ht =>
    by_cases hn : n < D
    · rw [hD n hn, Submodule.mem_bot] at ht
      rw [ht, map_zero]
      exact zero_mem _
    · exact Hom₂.mem_degreeGE_of_mem_degree (not_lt.1 hn)
        (posLift_mem_degree hQ0 hQs hR C h a ul ht)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add t t' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'

/-- The homogeneous component of degree `n` of the lift of an arrow of `B` is the lift of an
arrow of degree `n`. -/
theorem proj_posLift_mem (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ)
    (hRh : ∀ a x y ρ, ρ ∈ R a x y →
      ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n)
    (a : X) (ul : List (Letter I)) {x y : List I} (t : HalfHom Q x y) (n : ℤ) :
    Hom₂.proj (Gen.deg C h (leftDeg C h)) hRh a (ul.reverse ++ Eword x) (ul.reverse ++ Eword y)
        n (posLift hQ0 hQs hR a ul x y t) ∈
      (halfDegree Q C.pairing x y n).map (posLift hQ0 hQs hR a ul x y) := by
  have ht : t ∈ ⨆ n, halfDegree Q C.pairing x y n := by
    rw [Hom₂.iSup_degree]
    exact Submodule.mem_top
  induction ht using Submodule.iSup_induction' with
  | mem m t ht =>
    rw [Hom₂.proj_of_mem_degree hRh (posLift_mem_degree hQ0 hQs hR C h a ul ht)]
    split_ifs with hnm
    · subst hnm
      exact Submodule.mem_map_of_mem ht
    · exact zero_mem _
  | zero =>
    rw [map_zero, map_zero]
    exact zero_mem _
  | add t t' _ _ ih ih' =>
    rw [map_add, map_add]
    exact add_mem ih ih'

end PosLift

section Caps

variable (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ)

/-- The nested caps from `F_b E_(b.reverse)` to the empty word act by a homogeneous
2-morphism. -/
theorem exists_actsOn_capsOp (a : X) (br : List I) :
    ∃ (d : ℤ) (κ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        ((Fword br).reverse ++ Eword br) []),
      κ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a ((Fword br).reverse ++ Eword br) [] d ∧
        ActsOn (capsOp a br) ((Fword br).reverse ++ Eword br) [] κ := by
  induction br with
  | nil => exact ⟨0, Hom₂.one R a [], Hom₂.one_mem_degree a [], actsOn_one []⟩
  | cons j br ih =>
    obtain ⟨d, κ, hκ, hact⟩ := ih
    have hm : whisk k (Fword br).reverse (Eword br)
        (gen k α (wordAct (act α) (Eword br) a) [] (Gen.lcounit j) []) ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a
          ((Fword (j :: br)).reverse ++ Eword (j :: br)) ((Fword br).reverse ++ Eword br) :=
      Hom₂.whisk_mem_cells_of_eq (Fword br).reverse (Eword br) rfl (by simp) (by simp)
        (gen_lcounit_mem_cells _ [] j [])
    have hdeg := whisk_mem_homogeneousPart (Fword br).reverse (Eword br)
      (gen_lcounit_mem_homogeneousPart (k := k) (α := α) (C := C) (h := h)
        (wordAct (act α) (Eword br) a) [] j [])
    refine ⟨_ + d, Hom₂.comp (Hom₂.mk R _ hm) κ,
      Hom₂.comp_mem_degree (Hom₂.mk_mem_degree hm hdeg) hκ, ?_⟩
    rw [capsOp_cons]
    refine ActsOn.mul (actsOn_of_rep hm ?_ fun g =>
      P_Zlcounit a (Fword br) [] j (Eword br) _ (by simp) g) hact
    rw [rep_whisk_gen k α a _ (Fword br).reverse (Eword br) [] [] (Gen.lcounit j) rfl,
      List.reverse_reverse]
    rfl

end Caps

section Bubbles

variable {h : I → X →+ ℤ} {c : X → I → kˣ} [HasLeftRel α h Q c R]
  (C : QuantumGroup.CartanDatum I)

include Q c

/-- A clockwise bubble at the empty word acts by an endomorphism of the empty word that is a
scalar up to endomorphisms of positive degree: it is zero in negative degree and a scalar in
degree zero. -/
theorem exists_actsOn_ZbubCW (a : X) (i : I) (m : ℕ) :
    ∃ β, ActsOn (ZbubCW a [] i m [] : Module.End k (UFam k α R a)) [] [] β ∧
      Hom₂.IsScalarModPos (Gen.deg C h (leftDeg C h)) R a β := by
  have hm := bubbleCW_mem_cells (k := k) (α := α) a i m
  have hact : ActsOn (ZbubCW a [] i m [] : Module.End k (UFam k α R a)) [] []
      (Hom₂.mk R (bubbleCW k α a i m) hm) := by
    refine actsOn_of_rep hm ?_ fun g => P_Zlunit a [] [] i [] [] rfl _
    have e := rep_whisk_bubbleCW (R := R) k α a a [] [] i m rfl
    rw [whisk_nil] at e
    exact e.symm
  refine ⟨_, hact, ?_⟩
  have hdeg : Hom₂.mk R (bubbleCW k α a i m) hm ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a
      [] [] (2 * (C.d i : ℤ) * (1 - h i a + m)) :=
    Hom₂.mk_mem_degree hm (bubbleCW_mem_homogeneousPart a i m)
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  rcases lt_trichotomy (1 - h i a + (m : ℤ)) 0 with hlt | heq | hgt
  · have h0 : Hom₂.mk R (bubbleCW k α a i m) hm = 0 := by
      rw [← hact.apply_seed, ZbubCW_of_lt a [] i [] (by rw [wordAct_nil]; omega)]
      rfl
    rw [h0]
    exact Hom₂.isScalarModPos_zero
  · have h1 : Hom₂.mk R (bubbleCW k α a i m) hm = (c a i : k) • Hom₂.one R a [] := by
      rw [← hact.apply_seed, ZbubCW_of_eq a [] i [] (by rw [wordAct_nil]; omega)]
      change (c a i : k) • (P a [] [] (seed k α R a) : UFam k α R a) [] [] = _
      rw [seed, P_P, ← seed, seed_nil_nil]
    rw [h1]
    exact Hom₂.isScalarModPos_smul_one _
  · exact Hom₂.isScalarModPos_of_mem_degree (by positivity) hdeg

/-- A counterclockwise bubble at the empty word acts by an endomorphism of the empty word that
is a scalar up to endomorphisms of positive degree: it is zero in negative degree and a scalar
in degree zero. -/
theorem exists_actsOn_ZbubCCW (a : X) (i : I) (m : ℕ) :
    ∃ β, ActsOn (ZbubCCW a [] i m [] : Module.End k (UFam k α R a)) [] [] β ∧
      Hom₂.IsScalarModPos (Gen.deg C h (leftDeg C h)) R a β := by
  have hm := bubbleCCW_mem_cells (k := k) (α := α) a i m
  have hact : ActsOn (ZbubCCW a [] i m [] : Module.End k (UFam k α R a)) [] []
      (Hom₂.mk R (bubbleCCW k α a i m) hm) := by
    refine actsOn_of_rep hm ?_ fun g => P_Zunit a [] [] i [] [] rfl _
    have e := rep_whisk_bubbleCCW (R := R) k α a a [] [] i m rfl
    rw [whisk_nil] at e
    exact e.symm
  refine ⟨_, hact, ?_⟩
  have hdeg : Hom₂.mk R (bubbleCCW k α a i m) hm ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a
      [] [] (2 * (C.d i : ℤ) * (1 + h i a + m)) :=
    Hom₂.mk_mem_degree hm (bubbleCCW_mem_homogeneousPart a i m)
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  rcases lt_trichotomy (1 + h i a + (m : ℤ)) 0 with hlt | heq | hgt
  · have h0 : Hom₂.mk R (bubbleCCW k α a i m) hm = 0 := by
      rw [← hact.apply_seed, ZbubCCW_of_lt a [] i [] (by rw [wordAct_nil]; omega)]
      rfl
    rw [h0]
    exact Hom₂.isScalarModPos_zero
  · have h1 : Hom₂.mk R (bubbleCCW k α a i m) hm =
        (((c a i)⁻¹ : kˣ) : k) • Hom₂.one R a [] := by
      rw [← hact.apply_seed, ZbubCCW_of_eq a [] i [] (by rw [wordAct_nil]; omega)]
      change (((c a i)⁻¹ : kˣ) : k) • (P a [] [] (seed k α R a) : UFam k α R a) [] [] = _
      rw [seed, P_P, ← seed, seed_nil_nil]
    rw [h1]
    exact Hom₂.isScalarModPos_smul_one _
  · exact Hom₂.isScalarModPos_of_mem_degree (by positivity) hdeg

/-- A polynomial in the bubbles at the empty word acts by an endomorphism of the empty word
that is a scalar up to endomorphisms of positive degree. -/
theorem exists_actsOn_of_mem_adjoin_farBub (a : X) {B : Module.End k (UFam k α R a)}
    (hB : B ∈ Algebra.adjoin k (farBub k α R a)) :
    ∃ β, ActsOn B [] [] β ∧ Hom₂.IsScalarModPos (Gen.deg C h (leftDeg C h)) R a β := by
  induction hB using Algebra.adjoin_induction with
  | mem B hB =>
    obtain ⟨i, m, rfl | rfl⟩ := hB
    · exact exists_actsOn_ZbubCW C a i m
    · exact exists_actsOn_ZbubCCW C a i m
  | algebraMap r => exact ⟨_, actsOn_algebraMap r [], Hom₂.isScalarModPos_smul_one r⟩
  | add B B' _ _ ih ih' =>
    obtain ⟨β, hβ, hs⟩ := ih
    obtain ⟨β', hβ', hs'⟩ := ih'
    exact ⟨_, hβ.add hβ', hs.add hs'⟩
  | mul B B' _ _ ih ih' =>
    obtain ⟨β, hβ, hs⟩ := ih
    obtain ⟨β', hβ', hs'⟩ := ih'
    exact ⟨_, hβ.mul hβ', hs.comp hs'⟩

end Bubbles

section Assembly

variable {h : I → X →+ ℤ} {c : X → I → kˣ} [HasLeftRel α h Q c R]
  (C : QuantumGroup.CartanDatum I) (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

include c in
/-- If the 2-morphisms from `F_b E_x` to the empty word are spanned by the normal forms, every
such 2-morphism is a sum of composites of the lift of an arrow of `B` from `x` to
`b.reverse`, a 2-morphism `κ` by which the nested caps act, and an endomorphism of the empty
word that is a scalar up to endomorphisms of positive degree. -/
theorem exists_eq_sum_comp_of_star {a : X} (hstar : Star k α R a) (br x : List I)
    {κ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      ((Fword br).reverse ++ Eword br) []}
    (hκ : ActsOn (capsOp a br) ((Fword br).reverse ++ Eword br) [] κ)
    (ξ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      ((Fword br).reverse ++ Eword x) []) :
    ∃ (n : ℕ) (t : Fin n → HalfHom Q x br)
      (β : Fin n → Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a [] []),
      (∀ j, Hom₂.IsScalarModPos (Gen.deg C h (leftDeg C h)) R a (β j)) ∧
        ξ = ∑ j, Hom₂.comp (Hom₂.comp (posLift hQ0 hQs hR a (Fword br) x br (t j)) κ) (β j) := by
  obtain ⟨p, hp, rfl⟩ := Hom₂.exists_mk ξ
  obtain ⟨n, T, B, hT, hB, hsum⟩ := hstar br x p hp
  choose t ht using fun j => (hT j).exists_actsOn hQ0 hQs hR
  choose β hβ hβs using fun j => exists_actsOn_of_mem_adjoin_farBub C a (hB j)
  refine ⟨n, t, β, hβs, ?_⟩
  have h2 : (PresentedBicategory.wordProj k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R a ((Fword br).reverse ++ Eword x)
      (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a p
        (seed k α R a)) : UFam k α R a) ((Fword br).reverse ++ Eword x) [] = Hom₂.mk R p hp := by
    rw [wordProj_apply_self, rep_apply_of_mem_cells hp, seed_nil_nil, Hom₂.comp_one]
  have h1 : Hom₂.mk R p hp = (∑ j, T j (capsOp a br (B j (seed k α R a))) : UFam k α R a)
      ((Fword br).reverse ++ Eword x) [] :=
    h2.symm.trans (congrFun (congrFun hsum ((Fword br).reverse ++ Eword x)) [])
  rw [h1, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 := hβ j _ (wordProj_seed a)
  have e2 := hκ _ e1.1
  have e3 := ht j _ e2.1
  rw [e3.2, e2.2, e1.2, seed_nil_nil, Hom₂.comp_one, Hom₂.comp_assoc]

include c hQ0 hQs hR in
/-- The two finiteness properties of the graded space of the 2-morphisms from a word `F_b E_x`
to the empty word, when these 2-morphisms are spanned by the normal forms: the degrees are
bounded below, and every homogeneous part is finitely generated up to the composites with
endomorphisms of positive degree of the empty word. -/
theorem exists_degree_eq_bot_and_finset_of_star
    (hRh : ∀ a x y ρ, ρ ∈ R a x y →
      ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n)
    (hQ : KLRAlgebra.IsHomogeneous C.pairing Q) {a : X} (hstar : Star k α R a)
    (br x : List I) :
    (∃ N : ℤ, ∀ n < N, ∀ ξ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) R a ((Fword br).reverse ++ Eword x) [],
        ξ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a
          ((Fword br).reverse ++ Eword x) [] n → ξ = 0) ∧
      ∀ n : ℤ, ∃ S : Finset (Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          R a ((Fword br).reverse ++ Eword x) []),
        ∀ ξ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a ((Fword br).reverse ++ Eword x) [] n,
          ∃ y ∈ Submodule.span k (S : Set (Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
              (Gen.cod leftCod) R a ((Fword br).reverse ++ Eword x) [])),
            ξ - y ∈ Hom₂.posIdeal (Gen.deg C h (leftDeg C h)) R a
              ((Fword br).reverse ++ Eword x) := by
  classical
  have : Fact (KLRAlgebra.IsHomogeneous C.pairing Q) := ⟨hQ⟩
  have hpos : ∀ i, 0 < C.pairing i i := fun i => by
    have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag]
    positivity
  obtain ⟨D, hD, hfg⟩ := exists_halfDegree_eq_bot_and_fg (Q := Q) C.pairing C.symm hpos x br
  obtain ⟨d, κ, hκd, hκ⟩ := exists_actsOn_capsOp (k := k) (α := α) (R := R) C h a br
  -- the composite of the lift of an arrow of `B` with the caps, as a linear map
  let Ψ : HalfHom Q x br →ₗ[k] Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R a ((Fword br).reverse ++ Eword x) [] :=
    { toFun := fun t => Hom₂.comp (posLift hQ0 hQs hR a (Fword br) x br t) κ
      map_add' := fun t t' => by rw [map_add, Hom₂.add_comp]
      map_smul' := fun r t => by
        rw [map_smul, Hom₂.smul_comp]
        rfl }
  have hΨ : ∀ t, Ψ t = Hom₂.comp (posLift hQ0 hQs hR a (Fword br) x br t) κ := fun _ => rfl
  have hΨge : ∀ t, Ψ t ∈ Hom₂.degreeGE (Gen.deg C h (leftDeg C h)) R a
      ((Fword br).reverse ++ Eword x) [] (D + d) := fun t =>
    Hom₂.comp_mem_degreeGE (posLift_mem_degreeGE hQ0 hQs hR C h a (Fword br) hD t) hκd
  refine ⟨⟨D + d, fun n hn ξ hξ => ?_⟩, fun n => ?_⟩
  · obtain ⟨N, t, β, hβ, rfl⟩ := exists_eq_sum_comp_of_star C hQ0 hQs hR hstar br x hκ ξ
    refine Hom₂.eq_zero_of_mem_degree_of_mem_degreeGE hRh hξ ?_ hn
    exact Submodule.sum_mem _ fun j _ => (hβ j).degreeGE _ _ _ (hΨge (t j))
  · obtain ⟨S₀, hS₀⟩ := hfg (n - d)
    refine ⟨S₀.image Ψ, fun ξ hξ => ?_⟩
    obtain ⟨N, t, β, hβ, hξeq⟩ := exists_eq_sum_comp_of_star C hQ0 hQs hR hstar br x hκ ξ
    choose r hr using fun j => (hβ j).scalar
    -- up to composites with endomorphisms of positive degree, `ξ` is `Ψ` of an arrow of `B`
    have h1 : ξ - Ψ (∑ j, r j • t j) ∈ Hom₂.posIdeal (Gen.deg C h (leftDeg C h)) R a
        ((Fword br).reverse ++ Eword x) := by
      rw [hξeq, map_sum, ← Finset.sum_sub_distrib]
      refine sum_mem fun j _ => ?_
      rw [map_smul]
      exact hr j _ (Ψ (t j))
    -- take the homogeneous components of degree `n`
    have h2 := Hom₂.proj_mem_posIdeal hRh h1 n
    rw [map_sub, Hom₂.proj_of_mem_degree hRh hξ, if_pos rfl, hΨ, Hom₂.proj_comp hRh _ hκd] at h2
    obtain ⟨t', ht', ht'eq⟩ := proj_posLift_mem hQ0 hQs hR C h hRh a (Fword br)
      (∑ j, r j • t j) (n - d)
    rw [← ht'eq] at h2
    refine ⟨Ψ t', ?_, h2⟩
    rw [Finset.coe_image, ← Submodule.map_span, hS₀]
    exact Submodule.mem_map_of_mem ht'

end Assembly

end Spanning

open CategoryTheory.Bicategory

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X}
  {h : I → X →+ ℤ}

/-- The finiteness properties `KacMoody.U.EndoFD` of the 2-morphisms to the identity, for a
1-morphism of `U` from a weight to itself whose word is `F_b E_x`, when the 2-morphisms from
the words `F_b E_x` to the empty word are spanned by the normal forms. -/
theorem U.endoFD_of_val_eq_of_star [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
    {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hstar : ∀ a : X, Spanning.Star k α
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a)
    (a : U k α h Q c) (br x : List I) (w : a ⟶ a)
    (hw : w.1 = (Spanning.Fword br).reverse ++ Spanning.Eword x) :
    U.EndoFD C hα hQ0 hQ w := by
  have : HasLeftRel α h Q c (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_right⟩
  have key := Spanning.exists_degree_eq_bot_and_finset_of_star
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) C hQ0 hQs
    (fun _ _ _ => Set.subset_union_left)
    (fun lam x y _ hρ _ => hρ.elim
      (coreRel_homogeneous (leftDeg C h) hα (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0
        lam x y) (extendedRel_homogeneous hα c lam x y))
    (isHomogeneous_of_isWeightedHomogeneous C hQ) (hstar a.as) br x
  rw [← hw] at key
  obtain ⟨⟨N, hN⟩, hfin⟩ := key
  refine ⟨⟨N, fun n hn => (AddSubgroup.eq_bot_iff_forall _).2 fun ξ hξ => hN n hn ξ hξ⟩,
    fun n => ?_⟩
  obtain ⟨S, hS⟩ := hfin n
  refine ⟨S, fun ξ hξ => ?_⟩
  obtain ⟨y, hy, hξy⟩ := hS ξ hξ
  refine ⟨y, hy, AddSubgroup.closure_mono ?_ hξy⟩
  rintro _ ⟨m, π, η, hm, hπ, rfl⟩
  refine ⟨m, π, η, hm, hπ, ?_⟩
  exact (leftUnitor_inv_whiskerRight_leftUnitor_hom_comp (B := U k α h Q c) (a := a) (w := w)
    π η).symm

/-- **Finiteness of the 2-morphisms from a word `F_b E_x` to the identity.** If, over every
base weight, the 2-morphisms of `U` from the words `F_b E_x` to the empty word are spanned by
the normal forms (`KacMoody.Spanning.Star`), then for every 1-morphism `F_b E_x` from a weight
to itself the graded space of the 2-morphisms to the identity 1-morphism has the finiteness
properties `KacMoody.U.EndoFD`: the degrees are bounded below, and every homogeneous part is
finitely generated up to the 2-morphisms divisible by an endomorphism of positive degree of
the identity 1-morphism. The matrix `Q` is assumed symmetric, `Q_ts(u, v) = Q_st(v, u)`, as it
is for the standard choice of `Q`. -/
theorem U.endoFD_normallyOrdered_of_star [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
    {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hstar : ∀ a : X, Spanning.Star k α
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a)
    (a : U k α h Q c) (br x : List I)
    (hw : wordAct (act α) ((Spanning.Fword br).reverse ++ Spanning.Eword x) a.as = a.as) :
    U.EndoFD C hα hQ0 hQ
      (homMk ((Spanning.Fword br).reverse ++ Spanning.Eword x) hw : a ⟶ a) :=
  U.endoFD_of_val_eq_of_star C hα hQ0 hQ hQs hstar a br x _ rfl

end KacMoody
