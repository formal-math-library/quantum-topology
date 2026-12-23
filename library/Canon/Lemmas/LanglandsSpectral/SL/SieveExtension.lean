import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Restriction to a union of two parts of the base

Let `W` be over a simplicial set `K` and `D₁`, `D₂` parts of `K`, the first closed under targets of
edges.  For a map `β` from `D₂` to `W` over `K` the extensions of `β` are the fibre of restriction
of mapping objects over the section given by `β`.  If restriction to `D₁` is a trivial fibration on
maps into the extensions of every `β`, then restriction to `D₁ ⊔ D₂` is one on maps into `W`.

## Main definitions and results

* `LanglandsSpectral.sectionExtensions`: the extensions of a map on a part of the base.
* `LanglandsSpectral.restricts_ι_union`: the reduction.
* `LanglandsSpectral.restricts_ι_of_trivialFibrations`: restriction to one part, when the extensions
  are trivial fibrations.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {K : SSet.{u}} (W : Over K)

/-- The inclusion of a part of the base, over the base. -/
abbrev partInclusion (D : K.Subcomplex) : Over.mk D.ι ⟶ Over.mk (𝟙 K) :=
  Over.homMk D.ι (Category.comp_id _)

/-- The section of the mapping object out of a part `D` given by a map `β` out of `D`: its value at
an arrow is the value of `β` at the end. -/
def extensionSection {D : K.Subcomplex} (β : Over.mk D.ι ⟶ W) :
    Over.mk (𝟙 K) ⟶ mappingFibration (Over.mk D.ι) W :=
  ofAdjunct (Over.homMk (tripleEnd (𝟙 K) D.ι ≫ β.left)
    ((Category.assoc _ _ _).trans (congrArg (tripleEnd (𝟙 K) D.ι ≫ ·) (Over.w β))))

/-- The extensions to the arrows out of every point of a map on a part of the base. -/
def sectionExtensions {D : K.Subcomplex} (β : Over.mk D.ι ⟶ W) : Over K :=
  Over.mk (pullback.snd (precomp (partInclusion D) W).left (extensionSection W β).left)

variable {W}

/-- The end of a triple lies in a full part closed under targets of edges when the point does. -/
theorem tripleEnd_mem {T : SSet.{u}} (σ : T ⟶ K) {P : Set (K _⦋0⦌)}
    (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) {d : SimplexCategoryᵒᵖ}
    {x : (arrowTriples σ (𝟙 K)).obj d}
    (hx : (triplePoint σ (𝟙 K) ≫ σ).app d x ∈ (fullSubcomplex K P).obj d) :
    (tripleEnd σ (𝟙 K)).app d x ∈ (fullSubcomplex K P).obj d := by
  intro v
  have key : ∀ y : (arrowTriples σ (𝟙 K)) _⦋0⦌,
      (triplePoint σ (𝟙 K) ≫ σ).app _ y ∈ P → (tripleEnd σ (𝟙 K)).app _ y ∈ P := by
    intro y hy
    let g := SSet.yonedaEquiv.symm y ≫ tripleArrow σ (𝟙 K)
    let e : (Δ[1] : SSet.{u}) ⟶ K := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      toHomotopy g
    have hends : ∀ (i : Fin 2), e.app _ (SSet.stdSimplex.obj₀Equiv.symm i) =
        SSet.yonedaEquiv (g ≫ SSet.evalAt K (SSet.stdSimplex.obj₀Equiv.symm i)) := by
      intro i
      rw [comp_evalAt, SSet.yonedaEquiv_comp]
      refine congrArg ((toHomotopy g).app _) ?_
      exact Prod.ext (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)) rfl
    have h₀ : e.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = (triplePoint σ (𝟙 K) ≫ σ).app _ y := by
      rw [hends 0]
      refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
        (congrArg (SSet.yonedaEquiv.symm y ≫ ·) (triplePoint_comp σ (𝟙 K)).symm))).trans ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have h₁ : e.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = (tripleEnd σ (𝟙 K)).app _ y := by
      rw [hends 1]
      refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
        (congrArg (SSet.yonedaEquiv.symm y ≫ ·)
          ((tripleArrow_comp σ (𝟙 K)).trans (Category.comp_id _))))).trans ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← h₁]
    exact hP _ _ (SSet.Edge.mk (SSet.yonedaEquiv e) (δ_one_yonedaEquiv e) (δ_zero_yonedaEquiv e))
      (h₀ ▸ hy)
  rw [← NatTrans.naturality_apply]
  exact key _ (by rw [NatTrans.naturality_apply]; exact hx v)

/-- A point of a simplicial set over the base as the triple with constant arrow and itself as
end. -/
def endTriple {A : SSet.{u}} (σ : A ⟶ K) : A ⟶ arrowTriples σ (𝟙 K) :=
  triplesLift σ (𝟙 K) (𝟙 A) (σ ≫ constArrow K) σ
    (by rw [Category.assoc, constArrow_source, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, constArrow_target, Category.comp_id])

/-- The triple with constant arrow is natural in the point. -/
theorem endTriple_naturality {A A' : SSet.{u}} (k : A' ⟶ A) (σ : A ⟶ K) {σ' : A' ⟶ K}
    (hk : k ≫ σ = σ') :
    k ≫ endTriple σ = endTriple σ' ≫ arrowTriplesMap k hk (𝟙 K) := by
  subst hk
  refine triples_ext ?_ ?_ ?_
  · simp only [endTriple, Category.assoc, triplesLift_point, arrowTriplesMap_point,
      triplesLift_point_assoc, Category.id_comp, Category.comp_id]
  · simp only [endTriple, Category.assoc, triplesLift_arrow, arrowTriplesMap_arrow]
  · simp only [endTriple, Category.assoc, triplesLift_end, arrowTriplesMap_end]

/-- Over a part where the value is prescribed, a map to the extensions has that value. -/
theorem value_on_part {D : K.Subcomplex} {β : Over.mk D.ι ⟶ W} {T : Over K}
    (φ : T ⟶ mappingFibration (Over.mk (𝟙 K)) W)
    (hφ : φ ≫ precomp (partInclusion D) W =
      (Over.homMk T.hom (Category.comp_id _) : T ⟶ Over.mk (𝟙 K)) ≫ extensionSection W β)
    {A : SSet.{u}} (i : A ⟶ T.left) (b : A ⟶ (D : SSet.{u})) (hb : b ≫ D.ι = i ≫ T.hom) :
    i ≫ endTriple T.hom ≫ adjunctMap φ = b ≫ β.left := by
  have h := congrArg adjunctMap hφ
  rw [adjunctMap_precomp, adjunctMap_comp, extensionSection, adjunctMap_ofAdjunct] at h
  let c : A ⟶ arrowTriples T.hom D.ι :=
    triplesLift T.hom D.ι i (b ≫ D.ι ≫ constArrow K) b
      (by rw [← hb, Category.assoc, Category.assoc, constArrow_source, Category.comp_id])
      (by rw [Category.assoc, Category.assoc, constArrow_target, Category.comp_id])
  have hc : i ≫ endTriple T.hom = c ≫ endMap T.hom D.ι (z := 𝟙 K) (Category.comp_id _) := by
    refine triples_ext ?_ ?_ ?_
    · simp only [endTriple, c, Category.assoc, triplesLift_point, Category.comp_id, endMap_point]
    · simp only [endTriple, c, Category.assoc, triplesLift_arrow, endMap_arrow]
      rw [reassoc_of% hb]
    · simp only [endTriple, c, Category.assoc, triplesLift_end, endMap_end, triplesLift_end_assoc]
      exact hb.symm
  refine ((reassoc_of% hc) (adjunctMap φ)).trans ((congrArg (c ≫ ·) h).trans ?_)
  refine (congrArg (c ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ β.left) (arrowTriplesMap_end _ _ _)))).trans ?_
  exact triplesLift_end_assoc _ _ _ _ _ _ _ _

/-- The boundary of a product with a simplex together with a part of the base times the simplex. -/
abbrev extensionDomain (D : K.Subcomplex) (n : ℕ) : (K ⊗ (Δ[n] : SSet.{u})).Subcomplex :=
  SSet.Subcomplex.range (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) ⊔
    D.preimage (fst K Δ[n])

/-- A map on the boundary and a compatible one on a part glue on the domain of extension. -/
theorem exists_glue_extensionDomain {D₁ D : K.Subcomplex} (hD : D₁ ≤ D) {n : ℕ}
    (z : Over.mk D.ι ⟶ W) (U : K ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left) (hU : U ≫ W.hom = fst _ _)
    (hUz : (D.ι ▷ (∂Δ[n] : SSet.{u})) ≫ U = fst _ _ ≫ z.left) :
    ∃ t : (extensionDomain D₁ n : SSet.{u}) ⟶ W.left,
      t ≫ W.hom = (extensionDomain D₁ n).ι ≫ fst _ _ ∧
      SSet.Subcomplex.lift (B := extensionDomain D₁ n)
        (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) le_sup_left ≫ t = U ∧
      ∀ d (x : (extensionDomain D₁ n : SSet.{u}).obj d) (h : x.1.1 ∈ D.obj d),
        t.app d x = z.left.app d ⟨x.1.1, h⟩ := by
  let bd : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := ∂Δ[n].ι
  let f : K ⊗ (∂Δ[n] : SSet.{u}) ⟶ K ⊗ Δ[n] := K ◁ bd
  let g : (D₁ : SSet.{u}) ⊗ Δ[n] ⟶ K ⊗ Δ[n] := D₁.ι ▷ Δ[n]
  let v₁ : (D₁ : SSet.{u}) ⊗ Δ[n] ⟶ W.left :=
    fst _ _ ≫ SSet.Subcomplex.homOfLE hD ≫ z.left
  have : Mono f := ⟨fun p q h ↦ CartesianMonoidalCategory.hom_ext _ _
    (by simpa [f] using h =≫ fst _ _) ((cancel_mono bd).1 (by simpa [f] using h =≫ snd _ _))⟩
  have : Mono g := ⟨fun p q h ↦ CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono D₁.ι).1 (by simpa [g] using h =≫ fst _ _)) (by simpa [g] using h =≫ snd _ _)⟩
  let C := extensionDomain D₁ n
  have hC : C ≤ SSet.Subcomplex.range f ⊔ SSet.Subcomplex.range g :=
    sup_le le_sup_left fun d x hx ↦ Or.inr ⟨(⟨x.1, hx⟩, x.2), rfl⟩
  have hUz' : ∀ d (x : K.obj d) (s : (∂Δ[n] : SSet.{u}).obj d) (h : x ∈ D.obj d),
      U.app d (x, s) = z.left.app d ⟨x, h⟩ := fun d x s h ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hUz d)
      ((⟨x, h⟩, s) : ((D : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u})).obj d)
  obtain ⟨t, ht₁, ht₂⟩ := exists_glue f g C hC U v₁ (by
    rintro d ⟨x, s⟩ ⟨⟨y, hy⟩, s'⟩ h
    obtain rfl : x = y := congrArg Prod.fst h
    exact hUz' d x s (hD d hy))
  refine ⟨t, NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_),
    NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      ht₁ d ⟨f.app d a, Or.inl ⟨a, rfl⟩⟩ a rfl), fun d x h ↦ ?_⟩
  · change W.hom.app d (t.app d x) = x.1.1
    obtain ⟨a, ha⟩ | ⟨a, ha⟩ := hC d x.2
    · rw [ht₁ d x a ha, ← ha]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hU d) a
    · rw [ht₂ d x a ha, ← ha]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w z) d) _
  · obtain ⟨⟨a, s⟩, ha⟩ | ⟨⟨⟨a, ha'⟩, s⟩, ha⟩ := hC d x.2
    · obtain rfl : a = x.1.1 := congrArg Prod.fst ha
      rw [ht₁ d x _ ha]
      exact hUz' d _ s h
    · rw [ht₂ d x _ ha]
      exact congrArg (z.left.app d) (Subtype.ext (congrArg Prod.fst ha :))

/-- A map on the domain of extension that has the given value over `D₂` is the value at constant
arrows of a map to the extensions. -/
theorem exists_map_extensions {P : Set (K _⦋0⦌)} (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
    {D₂ : K.Subcomplex} (β : Over.mk D₂.ι ⟶ W) {n : ℕ}
    (t : (extensionDomain (fullSubcomplex K P) n : SSet.{u}) ⟶ W.left)
    (ht₀ : t ≫ W.hom = (extensionDomain (fullSubcomplex K P) n).ι ≫ fst _ _)
    (htβ : ∀ d (x : (extensionDomain (fullSubcomplex K P) n : SSet.{u}).obj d)
      (h : x.1.1 ∈ D₂.obj d), t.app d x = β.left.app d ⟨x.1.1, h⟩) :
    ∃ φ : Over.mk ((extensionDomain (fullSubcomplex K P) n).ι ≫ fst K Δ[n]) ⟶
        mappingFibration (Over.mk (𝟙 K)) W,
      φ ≫ precomp (partInclusion D₂) W = (Over.homMk
        ((extensionDomain (fullSubcomplex K P) n).ι ≫ fst K Δ[n]) (Category.comp_id _) :
          _ ⟶ Over.mk (𝟙 K)) ≫ extensionSection W β ∧
      endTriple ((extensionDomain (fullSubcomplex K P) n).ι ≫ fst K Δ[n]) ≫ adjunctMap φ = t := by
  let C := extensionDomain (fullSubcomplex K P) n
  let σC : (C : SSet.{u}) ⟶ K := C.ι ≫ fst _ _
  let ψ : arrowTriples σC (𝟙 K) ⟶ (C : SSet.{u}) := SSet.Subcomplex.lift
    (lift (tripleEnd σC (𝟙 K)) (triplePoint σC (𝟙 K) ≫ C.ι ≫ snd K Δ[n])) (by
      rintro d _ ⟨y, rfl⟩
      obtain ⟨⟨a, s⟩, ha⟩ | h := ((triplePoint σC (𝟙 K)).app d y).2
      · exact Or.inl ⟨((tripleEnd σC (𝟙 K)).app d y, s), Prod.ext rfl (congrArg Prod.snd ha :)⟩
      · exact Or.inr (tripleEnd_mem σC hP h))
  have hψ₁ : ψ ≫ C.ι ≫ fst _ _ = tripleEnd σC (𝟙 K) :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fst K Δ[n]) (SSet.Subcomplex.lift_ι _ _))).trans (lift_fst _ _)
  let gC : (arrowsOut (Over.mk (𝟙 K))).obj (Over.mk σC) ⟶ W := Over.homMk (ψ ≫ t) (by
    rw [Category.assoc, ht₀, hψ₁]
    exact (Category.comp_id _).symm)
  refine ⟨ofAdjunct gC, ?_, ?_⟩
  · refine hom_ext_adjunctMap ?_
    rw [adjunctMap_precomp, adjunctMap_comp, adjunctMap_ofAdjunct, extensionSection,
      adjunctMap_ofAdjunct]
    refine Eq.trans ?_ ((congrArg (· ≫ β.left)
      (arrowTriplesMap_end σC (q := 𝟙 K) (Category.comp_id _) D₂.ι).symm).trans
        (Category.assoc _ _ _))
    refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
    let y' := (endMap σC D₂.ι (z := 𝟙 K) (Category.comp_id _)).app d y
    have h₁ : (ψ.app d y').1.1 = (tripleEnd σC (𝟙 K)).app d y' :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hψ₁ d) y' :)
    have h₂ : (tripleEnd σC (𝟙 K)).app d y' = ((tripleEnd σC D₂.ι).app d y).1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (endMap_end σC D₂.ι (z := 𝟙 K) (Category.comp_id _)) d) y
    refine (htβ d (ψ.app d y') ((h₁.trans h₂) ▸ ((tripleEnd σC D₂.ι).app d y).2)).trans ?_
    exact congrArg (β.left.app d) (Subtype.ext (h₁.trans h₂))
  · rw [adjunctMap_ofAdjunct]
    have hψct : endTriple σC ≫ ψ = 𝟙 _ := by
      refine (cancel_mono C.ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (endTriple σC ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans ?_))
      rw [Category.id_comp]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst]
        exact triplesLift_end _ _ _ _ _ _ _
      · rw [Category.assoc, lift_snd, ← Category.assoc, endTriple, triplesLift_point,
          Category.id_comp]
    exact (reassoc_of% hψct) t

/-- Two maps out of the domain of extension agree when they do on the boundary and on the part. -/
theorem extensionDomain_hom_ext {D : K.Subcomplex} {n : ℕ} {X : SSet.{u}}
    {p q : (extensionDomain D n : SSet.{u}) ⟶ X}
    (h₁ : SSet.Subcomplex.lift (B := extensionDomain D n)
        (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) le_sup_left ≫ p =
      SSet.Subcomplex.lift (B := extensionDomain D n)
        (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) le_sup_left ≫ q)
    (h₂ : ∀ d (x : (extensionDomain D n : SSet.{u}).obj d), x.1.1 ∈ D.obj d →
      p.app d x = q.app d x) : p = q :=
  NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    obtain ⟨a, ha⟩ | hx := x.2
    · obtain rfl : (⟨_, Or.inl ⟨a, rfl⟩⟩ : (extensionDomain D n : SSet.{u}).obj d) = x :=
        Subtype.ext ha
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) a
    · exact h₂ d x hx)

/-- A map to the extensions on the domain of extension extends to the product with the simplex. -/
theorem exists_extensions_extension {D₁ D₂ : K.Subcomplex} {n : ℕ}
    {β : Over.mk D₂.ι ⟶ W}
    (hE : LeftLocalization.Restricts (partInclusion D₁) (sectionExtensions W β))
    (φ : Over.mk ((extensionDomain D₁ n).ι ≫ fst K Δ[n]) ⟶ mappingFibration (Over.mk (𝟙 K)) W)
    (hφ : φ ≫ precomp (partInclusion D₂) W = (Over.homMk ((extensionDomain D₁ n).ι ≫ fst K Δ[n])
      (Category.comp_id _) : _ ⟶ Over.mk (𝟙 K)) ≫ extensionSection W β) :
    ∃ Φ : Over.mk (fst K (Δ[n] : SSet.{u})) ⟶ mappingFibration (Over.mk (𝟙 K)) W,
      Φ ≫ precomp (partInclusion D₂) W =
        (Over.homMk (fst K Δ[n]) (Category.comp_id _) : _ ⟶ Over.mk (𝟙 K)) ≫
          extensionSection W β ∧
      (Over.homMk (extensionDomain D₁ n).ι rfl : Over.mk ((extensionDomain D₁ n).ι ≫ fst K Δ[n]) ⟶
        Over.mk (fst K Δ[n])) ≫ Φ = φ := by
  let C := extensionDomain D₁ n
  let bd : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := ∂Δ[n].ι
  let f : K ⊗ (∂Δ[n] : SSet.{u}) ⟶ K ⊗ Δ[n] := K ◁ bd
  let g : (D₁ : SSet.{u}) ⊗ Δ[n] ⟶ K ⊗ Δ[n] := D₁.ι ▷ Δ[n]
  let σC : (C : SSet.{u}) ⟶ K := C.ι ≫ fst _ _
  let e : (C : SSet.{u}) ⟶ (sectionExtensions W β).left :=
    pullback.lift φ.left σC (congrArg CommaMorphism.left hφ)
  have he : e ≫ (sectionExtensions W β).hom = σC := pullback.lift_snd _ _ _
  -- extend
  let iU : K ⊗ (∂Δ[n] : SSet.{u}) ⟶ (C : SSet.{u}) := SSet.Subcomplex.lift f le_sup_left
  let iv : (D₁ : SSet.{u}) ⊗ Δ[n] ⟶ (C : SSet.{u}) := SSet.Subcomplex.lift g (by
    rintro d _ ⟨y, rfl⟩
    exact Or.inr y.1.2)
  have hiU : iU ≫ C.ι = f := SSet.Subcomplex.lift_ι _ _
  have hiv : iv ≫ C.ι = g := SSet.Subcomplex.lift_ι _ _
  obtain ⟨F', hF', hF'u, hF'v⟩ := LeftLocalization.exists_extension
    (hE bd (MorphismProperty.monomorphisms.infer_property _)) (iU ≫ e) (iv ≫ e)
    (by
      rw [Category.assoc]
      exact (congrArg (iU ≫ ·) he).trans ((reassoc_of% hiU) (fst _ _) |>.trans
        ((whiskerLeft_fst K bd).trans (Category.comp_id _).symm)))
    (by
      rw [Category.assoc]
      exact (congrArg (iv ≫ ·) he).trans ((reassoc_of% hiv) (fst _ _) |>.trans
        (whiskerRight_fst D₁.ι Δ[n])))
    (by
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ e) ((cancel_mono C.ι).1 ?_)
      rw [Category.assoc, Category.assoc, hiU, hiv]
      exact whisker_exchange D₁.ι bd)
  have hF : C.ι ≫ F' = e := extensionDomain_hom_ext
    ((reassoc_of% hiU) F' |>.trans hF'u) fun d x hx ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app hF'v d)
        ((⟨x.1.1, hx⟩, x.1.2) : ((D₁ : SSet.{u}) ⊗ (Δ[n] : SSet.{u})).obj d)
  have hF'' : F' ≫ pullback.snd (precomp (partInclusion D₂) W).left (extensionSection W β).left =
      fst K Δ[n] := hF'.trans (Category.comp_id _)
  have hw : (F' ≫ pullback.fst _ _) ≫ (mappingFibration (Over.mk (𝟙 K)) W).hom = fst K Δ[n] := by
    refine (Category.assoc _ _ _).trans ((congrArg (F' ≫ pullback.fst _ _ ≫ ·)
      (Over.w (precomp (partInclusion D₂) W)).symm).trans ?_)
    refine ((congrArg (F' ≫ ·) ((pullback.condition_assoc _).trans
      (congrArg (pullback.snd _ _ ≫ ·) (Over.w (extensionSection W β)))))).trans ?_
    exact (congrArg (F' ≫ ·) (Category.comp_id _)).trans hF''
  refine ⟨Over.homMk (F' ≫ pullback.fst _ _) hw, Over.OverMorphism.ext ?_,
    Over.OverMorphism.ext ((reassoc_of% hF) _ |>.trans (pullback.lift_fst _ _ _))⟩
  exact (Category.assoc _ _ _).trans ((congrArg (F' ≫ ·) pullback.condition).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (extensionSection W β).left) hF'')))

/-- **Extension over a union.**  A map on a union of two parts, the first full and closed under
targets of edges, extends compatibly with data on a boundary when maps on the first part into the
extensions of its restriction to the second do. -/
theorem exists_extension_union {P : Set (K _⦋0⦌)} (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
    (D₂ : K.Subcomplex) {n : ℕ}
    (z : Over.mk (fullSubcomplex K P ⊔ D₂).ι ⟶ W)
    (hE : LeftLocalization.Restricts (partInclusion (fullSubcomplex K P))
      (sectionExtensions W ((Over.homMk (SSet.Subcomplex.homOfLE le_sup_right) :
        Over.mk D₂.ι ⟶ Over.mk (fullSubcomplex K P ⊔ D₂).ι) ≫ z)))
    (U : K ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left) (hU : U ≫ W.hom = fst _ _)
    (hUz : ((fullSubcomplex K P ⊔ D₂).ι ▷ (∂Δ[n] : SSet.{u})) ≫ U = fst _ _ ≫ z.left) :
    ∃ w : K ⊗ (Δ[n] : SSet.{u}) ⟶ W.left, w ≫ W.hom = fst _ _ ∧
      (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) ≫ w = U ∧
      ((fullSubcomplex K P ⊔ D₂).ι ▷ (Δ[n] : SSet.{u})) ≫ w = fst _ _ ≫ z.left := by
  obtain ⟨t, ht₀, htU, htz⟩ :=
    exists_glue_extensionDomain (D₁ := fullSubcomplex K P) le_sup_left z U hU hUz
  obtain ⟨φ, hφ, hφt⟩ := exists_map_extensions hP
    ((Over.homMk (SSet.Subcomplex.homOfLE le_sup_right) :
      Over.mk D₂.ι ⟶ Over.mk (fullSubcomplex K P ⊔ D₂).ι) ≫ z) t ht₀
    fun d x h ↦ htz d x (Or.inr h)
  obtain ⟨Φ, hΦ, hΦφ⟩ := exists_extensions_extension hE φ hφ
  obtain ⟨w, hw, hwC, hwD⟩ : ∃ w : K ⊗ (Δ[n] : SSet.{u}) ⟶ W.left, w ≫ W.hom = fst _ _ ∧
      (extensionDomain (fullSubcomplex K P) n).ι ≫ w = t ∧
      (D₂.ι ▷ (Δ[n] : SSet.{u})) ≫ w = fst _ _ ≫
        SSet.Subcomplex.homOfLE (le_sup_right : D₂ ≤ fullSubcomplex K P ⊔ D₂) ≫ z.left := by
    refine ⟨endTriple (fst K (Δ[n] : SSet.{u})) ≫ adjunctMap Φ, ?_, ?_, ?_⟩
    · rw [Category.assoc, adjunctMap_hom]
      exact (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans (Category.comp_id _)
    · rw [← hφt, ← hΦφ, adjunctMap_comp]
      exact (reassoc_of% (endTriple_naturality (extensionDomain (fullSubcomplex K P) n).ι
        (fst K (Δ[n] : SSet.{u})) rfl)) _
    · exact value_on_part Φ hΦ (A := (D₂ : SSet.{u}) ⊗ Δ[n]) (D₂.ι ▷ Δ[n]) (fst _ _)
        (whiskerRight_fst _ _).symm
  refine ⟨w, hw, ?_, NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)⟩
  · rw [← htU, ← hwC]
    exact (reassoc_of% (SSet.Subcomplex.lift_ι (B := extensionDomain (fullSubcomplex K P) n)
      (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) le_sup_left)) w |>.symm
  obtain ⟨⟨x, hx⟩, s⟩ := p
  obtain hx₁ | hx₂ := hx
  · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app hwC d)
      (⟨(x, s), Or.inr hx₁⟩ : (extensionDomain (fullSubcomplex K P) n : SSet.{u}).obj d))).trans
        (htz d ⟨(x, s), Or.inr hx₁⟩ (Or.inl hx₁))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hwD d)
      ((⟨x, hx₂⟩, s) : ((D₂ : SSet.{u}) ⊗ (Δ[n] : SSet.{u})).obj d)

/-- A constant boundary problem for restriction to a union has a solution. -/
theorem exists_fill_union {P : Set (K _⦋0⦌)} (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
    (D₂ : K.Subcomplex)
    (hE : ∀ β : Over.mk D₂.ι ⟶ W, LeftLocalization.Restricts (partInclusion (fullSubcomplex K P))
      (sectionExtensions W β))
    {n : ℕ} (t : (mapOver (fullSubcomplex K P ⊔ D₂).ι W.hom) _⦋0⦌)
    (u : (∂Δ[n] : SSet.{u}) ⟶ mapOver (𝟙 K) W.hom)
    (hu : u ≫ mapOver.precomp (fullSubcomplex K P ⊔ D₂).ι (Category.comp_id _) W.hom =
      SSet.const t) :
    ∃ w : (Δ[n] : SSet.{u}) ⟶ mapOver (𝟙 K) W.hom,
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ w = u ∧
        w ≫ mapOver.precomp (fullSubcomplex K P ⊔ D₂).ι (Category.comp_id _) W.hom =
          SSet.const t := by
  let ev := mapOver.ev (fullSubcomplex K P ⊔ D₂).ι W.hom
  let z : Over.mk (fullSubcomplex K P ⊔ D₂).ι ⟶ W := Over.homMk (lift (𝟙 _) (SSet.const t) ≫ ev)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mapOver.ev_comp _ _)).trans
      ((lift_fst_assoc _ _ _).trans (Category.id_comp _))))
  have hz : ∀ A : SSet.{u}, (((fullSubcomplex K P ⊔ D₂ : K.Subcomplex) : SSet.{u}) ◁
      (SSet.const t : A ⟶ _)) ≫ ev = fst _ _ ≫ z.left := fun A ↦ by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ ev) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · exact (whiskerLeft_fst _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (fst _ _ ≫ ·) (lift_fst _ _)).trans (Category.comp_id _))).symm
    · exact (whiskerLeft_snd _ _).trans ((SSet.comp_const _ _).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fst _ _ ≫ ·) (lift_snd _ _)).trans (SSet.comp_const _ _))).symm)
  let U : K ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left := (K ◁ u) ≫ mapOver.ev (𝟙 K) W.hom
  have hU : U ≫ W.hom = fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mapOver.ev_comp _ _)).trans
      ((whiskerLeft_fst_assoc _ _ _).trans (Category.comp_id _)))
  have hUz : ((fullSubcomplex K P ⊔ D₂).ι ▷ (∂Δ[n] : SSet.{u})) ≫ U = fst _ _ ≫ z.left := by
    refine (whisker_exchange_assoc _ u _).symm.trans ?_
    refine (congrArg (_ ≫ ·) (mapOver.whiskerLeft_precomp_ev _
      (Category.comp_id _) W.hom).symm).trans ?_
    refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm.trans ?_
    exact (congrArg (fun f ↦ (_ ◁ f) ≫ ev) hu).trans (hz _)
  obtain ⟨w, hw, hwU, hwz⟩ := exists_extension_union hP D₂ z (hE _) U hU hUz
  refine ⟨mapOver.curry (𝟙 K) W.hom w (hw.trans (Category.comp_id _).symm), ?_, ?_⟩ <;>
    refine mapOver.hom_ext _ _ ?_
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
    exact hwU
  · refine Eq.trans ?_ (hwz.trans (hz Δ[n]).symm)
    refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (mapOver.whiskerLeft_precomp_ev _ (Category.comp_id _) W.hom)).trans ?_
    exact (whisker_exchange_assoc _ _ _).trans
      (congrArg (_ ≫ ·) (mapOver.whiskerLeft_curry_ev _ _ _ _))

/-- **Restriction to a union.**  Restriction to the union of two parts, the first full and closed
under targets of edges, is a trivial fibration on maps into `W` when restriction to the first is
one on maps into the extensions of every map on the second. -/
theorem restricts_ι_union (hW : SSet.leftFibrations W.hom) {P : Set (K _⦋0⦌)}
    (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) (D₂ : K.Subcomplex)
    (hE : ∀ β : Over.mk D₂.ι ⟶ W, LeftLocalization.Restricts (partInclusion (fullSubcomplex K P))
      (sectionExtensions W β)) :
    LeftLocalization.Restricts (partInclusion (fullSubcomplex K P ⊔ D₂)) W := by
  exact SSet.leftFibrations.rlp_monomorphisms_of_fibres
    (hW.leftFibrations_precomp (fullSubcomplex K P ⊔ D₂).ι (Category.comp_id _))
    fun t n u hu ↦ exists_fill_union hP D₂ hE t u hu

/-- Restriction to a part of the base is a trivial fibration on maps into `W` when the extensions of
every map on the part form a trivial fibration over the base. -/
theorem restricts_ι_of_trivialFibrations (hW : SSet.leftFibrations W.hom) (D : K.Subcomplex)
    (hE : ∀ β : Over.mk D.ι ⟶ W,
      (MorphismProperty.monomorphisms SSet.{u}).rlp (sectionExtensions W β).hom) :
    LeftLocalization.Restricts (partInclusion D) W := by
  have : fullSubcomplex K (∅ : Set (K _⦋0⦌)) = ⊥ := eq_bot_iff.2 fun d _ hx ↦
    (hx (SimplexCategory.const ⦋0⦌ d.unop 0)).elim
  have h := restricts_ι_union hW (P := ∅) (fun _ _ _ h ↦ h.elim) D fun β ↦
    restricts_of_rlp (partInclusion (fullSubcomplex K (∅ : Set (K _⦋0⦌)))) (hE β)
  rwa [this, bot_sup_eq] at h

end LanglandsSpectral

end
