import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalValue

/-!
# Universal values on faces of a chain

The parts of a face of a chain are parts of the chain, with the same spaces, transports and
values.  So a value of a restricted section is universal exactly when the value of the section at
the same parts is.

## Main results

* `LanglandsTheory.isUniversalValue_restrict_iff`: universality of values on faces.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  (τ : Fin (m + 1) →o Fin (n + 1))

/-- A map of parts of a face is the same edge of parts of the chain. -/
theorem partEdge_restrict {x y : SubOperation π (σ.whiskerLeft τ.monotone.functor)} (f : x ⟶ y) :
    partEdge f ≫ nerveMap (SubOperation.restrict σ τ) =
      partEdge ((SubOperation.restrict σ τ).map f) := by
  rw [SSet.yonedaEquiv_symm_comp]
  refine congrArg _ (ComposableArrows.ext₁ rfl rfl ?_)
  exact Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- An edge of parts of a face lies over the same edge of operations. -/
theorem partEdge_restrict_toOperation {x y : SubOperation π (σ.whiskerLeft τ.monotone.functor)}
    (f : x ⟶ y) : partEdge f ≫ nerveMap (SubOperation.toOperation _) =
      partEdge ((SubOperation.restrict σ τ).map f) ≫ nerveMap (SubOperation.toOperation σ) := by
  rw [← partEdge_restrict, Category.assoc]
  rfl

variable {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

/-- The value of a restricted section at a part is the value at the same part. -/
theorem partValue_restrict (x : SubOperation π (σ.whiskerLeft τ.monotone.functor)) :
    partValue x (hs.restrict _ _ _ τ) = partValue ((SubOperation.restrict σ τ).obj x) hs := by
  refine partsValue_restrict (partVertex ((SubOperation.restrict σ τ).obj x)) _
    (partVertex_toOperation (ω := ω) ((SubOperation.restrict σ τ).obj x)) _ _ τ _ _ ?_ hs
  exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

variable {x y : SubOperation π (σ.whiskerLeft τ.monotone.functor)} {f : x ⟶ y}

/-- A transport of a face read in the chain. -/
def transportOfRestrict (h : PartTransport ω β f) :
    PartTransport ω β ((SubOperation.restrict σ τ).map f) where
  target := h.target
  path := h.path
  path_toOperation :=
    h.path_toOperation.trans (congrArg (snd _ _ ≫ ·) (partEdge_restrict_toOperation τ f))
  path_base := h.path_base
  ι₀_path := h.ι₀_path
  ι₁_path := h.ι₁_path

/-- A transport of the chain between parts of a face read in the face. -/
def transportRestrict (h : PartTransport ω β ((SubOperation.restrict σ τ).map f)) :
    PartTransport ω β f where
  target := h.target
  path := h.path
  path_toOperation :=
    h.path_toOperation.trans (congrArg (snd _ _ ≫ ·) (partEdge_restrict_toOperation τ f).symm)
  path_base := h.path_base
  ι₀_path := h.ι₀_path
  ι₁_path := h.ι₁_path

/-- The arrow of sections of a transport of a face is that of the transport in the chain. -/
theorem edgeValue_restrict_face (h : PartTransport ω β f) :
    h.edgeValue (hs.restrict _ _ _ τ) = (transportOfRestrict τ h).edgeValue hs :=
  partsValue_restrict (partEdge ((SubOperation.restrict σ τ).map f)) h.path
    (transportOfRestrict τ h).path_toOperation _ h.path_base τ (partEdge f) h.path_toOperation
    (partEdge_restrict τ f) hs

/-- Classes of edges with the same simplex and equal ends agree. -/
theorem homMk_heq {X : SSet.{w}} {a b a' b' : X _⦋0⦌} (ha : a = a') (hb : b = b')
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    HomotopyCategory.homMk e.toTruncated ≍ HomotopyCategory.homMk e'.toTruncated := by
  subst ha hb
  obtain rfl : e = e' := SSet.Edge.ext h
  rfl

/-- A transport of a face has a universal arrow exactly when it has one in the chain. -/
theorem isUniversalOver_valueHom_restrict_iff (h : PartTransport ω β f) {c : FinPtd.{w}}
    (ψ : (SubOperation.toFinPtd (σ.whiskerLeft τ.monotone.functor)).obj y ⟶ c) :
    IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p y) (h.pullFunctor p)
        ((SubOperation.toFinPtd (σ.whiskerLeft τ.monotone.functor)).map f) ψ
        (h.valueHom (hs.restrict _ _ _ τ)) ↔
      IsUniversalOver (PartSections.index ω β p ((SubOperation.restrict σ τ).obj x))
        (PartSections.index ω β p ((SubOperation.restrict σ τ).obj y))
        ((transportOfRestrict τ h).pullFunctor p)
        ((SubOperation.toFinPtd σ).map ((SubOperation.restrict σ τ).map f)) ψ
        ((transportOfRestrict τ h).valueHom hs) := by
  have hx := congrArg SSet.yonedaEquiv (partValue_restrict τ hs x)
  have hy := congrArg SSet.yonedaEquiv (partValue_restrict τ hs y)
  have key : ∀ {y₁ y₂ : (sectionsOn p (partSpace.base ω β y)) _⦋0⦌} (_ : y₁ = y₂)
      (θ₁ : Edge (SSet.yonedaEquiv (partValue x (hs.restrict _ _ _ τ))) ((h.restrict p).app _ y₁))
      (θ₂ : Edge (SSet.yonedaEquiv (partValue ((SubOperation.restrict σ τ).obj x) hs))
        ((h.restrict p).app _ y₂)) (_ : θ₁.edge = θ₂.edge),
      IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p y) (h.pullFunctor p)
          ((SubOperation.toFinPtd (σ.whiskerLeft τ.monotone.functor)).map f) ψ
          (y := HomotopyCategory.mk y₁) (HomotopyCategory.homMk θ₁.toTruncated) ↔
        IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p y)
          (h.pullFunctor p)
          ((SubOperation.toFinPtd (σ.whiskerLeft τ.monotone.functor)).map f) ψ
          (y := HomotopyCategory.mk y₂) (HomotopyCategory.homMk θ₂.toTruncated) := by
    rintro y₁ _ rfl θ₁ θ₂ hθ
    exact isUniversalOver_congr rfl (congrArg HomotopyCategory.mk hx) (homMk_heq hx rfl θ₁ θ₂ hθ)
  exact key hy _ _ (congrArg SSet.yonedaEquiv (edgeValue_restrict_face τ hs h))

/-- **A value on a face is universal exactly when it is in the chain.** -/
theorem isUniversalValue_restrict_iff {c : FinPtd.{w}}
    (ψ : (SubOperation.toFinPtd (σ.whiskerLeft τ.monotone.functor)).obj y ⟶ c) :
    IsUniversalValue (hs.restrict _ _ _ τ) f ψ ↔
      IsUniversalValue hs ((SubOperation.restrict σ τ).map f) ψ :=
  ⟨fun ⟨h, hh⟩ => ⟨_, (isUniversalOver_valueHom_restrict_iff τ hs h ψ).1 hh⟩,
    fun ⟨h, hh⟩ => ⟨transportRestrict τ h,
      (isUniversalOver_valueHom_restrict_iff τ hs (transportRestrict τ h) ψ).2 hh⟩⟩

end LanglandsTheory
