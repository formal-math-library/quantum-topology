/-
Tensors of matching 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MatchedComposites
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.TransportSquares

/-!
# Tensors of matching 2-morphisms

A presentation is carried along a square whose image carries one 2-morphism to another. Tensored on
the right with a 1-morphism it is a presentation along the associator, and tensored on the left it
is one along the braiding. So the transports of matching 2-morphisms along the tensor comparison
match.

* `FurtherProofs.EmergentFermions.MatchedPoints.Matches.of_square`: matching along a square.
* `FurtherProofs.EmergentFermions.MatchedPoints.Matches.tensor`: transports match.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b a' b' : B} {x : a ⟶ b} {x' : a' ⟶ b'}
  {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂}

/-- Along an equivalence a 2-morphism of the second leg has at most one partner. -/
theorem LegsComm.unique_left (hx : Bicategory.IsEquivalence x') {s s' : u ⟶ u₂} {t : v ⟶ v₂}
    (h : LegsComm n m s t) (h' : LegsComm n m s' t) : s = s' := by
  obtain ⟨y, ⟨i⟩, ⟨j⟩⟩ := hx
  exact ((Bicategory.Equivalence.mkOfAdjointifyCounit i j).postcompEquivalence
    a).functor.map_injective ((cancel_mono m.hom).1 (h.trans h'.symm))

/-- Along an equivalence every 2-morphism of the second leg has a partner. -/
theorem LegsComm.exists_left (hx : Bicategory.IsEquivalence x') (n : u ≫ x' ≅ x ≫ v)
    (m : u₂ ≫ x' ≅ x ≫ v₂) (t : v ⟶ v₂) : ∃ s : u ⟶ u₂, LegsComm n m s t := by
  obtain ⟨y, ⟨i⟩, ⟨j⟩⟩ := hx
  obtain ⟨s, hs⟩ := ((Bicategory.Equivalence.mkOfAdjointifyCounit i j).postcompEquivalence
    a).functor.map_surjective (n.hom ≫ x ◁ t ≫ m.inv)
  refine ⟨s, ?_⟩
  unfold LegsComm
  rw [show s ▷ x' = n.hom ≫ x ◁ t ≫ m.inv from hs]
  simp

end FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

/-- The components of an equivalence of pseudofunctors are equivalences. -/
private theorem isEquivalence_app {A : Type*} [Bicategory A] {B : Type*} [Bicategory B]
    {F G : A ⥤ᵖ B} (e : Bicategory.Equivalence F G) (y : A) :
    Bicategory.IsEquivalence (e.hom.app y) :=
  let i := Bicategory.Equivalence.appEquivalence e y
  ⟨i.inv, ⟨i.unit⟩, ⟨i.counit⟩⟩

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MZ : MonoidalBicategory Z} {MC : MonoidalBicategory M}
  {MD : MonoidalBicategory D}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br MC} {K' : CentralHomomorphism Br MD} {a b c d : Z}

section Presents

variable {T : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
  {r : K.map T ⟶ K.map (𝟙 MZ.tensorUnit.unit)}

/-- A presentation is carried along a square. -/
theorem Presents.of_square {f g : a ⟶ b} {f' g' : c ⟶ d} {x : a ⟶ c} {x' : b ⟶ d}
    (hx : Bicategory.IsEquivalence x') {σ : f ≫ x' ≅ x ≫ f'} {τ : g ≫ x' ≅ x ≫ g'}
    {φ : K.map f ⟶ K.map g} {φ' : K.map f' ⟶ K.map g'}
    (h : LegsComm (K.mapSquare σ) (K.mapSquare τ) φ φ')
    {θ : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f ⟶ MZ.tensorHom T g}
    {θ' : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f' ⟶ MZ.tensorHom T g'}
    (hθ : LegsComm (MZ.tensorNat (Bicategory.idNat (𝟙 MZ.tensorUnit.unit)) σ)
      (MZ.tensorNat (Bicategory.idNat T) τ) θ θ') (h' : Presents K r θ' φ') :
    Presents K r θ φ := by
  obtain ⟨ζ', hr', hφ'⟩ := h'
  obtain ⟨ζ, hr⟩ := exists_transported r (𝟙 (K.map g))
  obtain ⟨ξ, hξ⟩ := exists_transported (𝟙 (K.map (𝟙 MZ.tensorUnit.unit))) φ
  have h₁ := (K.mapSquare_legsComm hθ).comp (Transported.tensorNat (legsComm_mapSquare_idNat r)
    (LegsComm.refl (K.mapSquare τ)) hr hr')
  have h₂ := Transported.tensorNat (legsComm_mapSquare_idNat (𝟙 (K.map (𝟙 MZ.tensorUnit.unit)))) h
    hξ hφ'
  refine ⟨ζ, hr, ?_⟩
  rwa [LegsComm.unique_left (SymBicatGeneral.isEquivalence_pseudofunctor_map K.toPseudofunctor
    (SymBicatGeneral.isEquivalence_tensorHom MZ.toTensorAssociator
      ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩ hx)) h₁ h₂]

/-- A presentation tensored on the right with a 1-morphism is a presentation along the
associator. -/
theorem Presents.tensorRight {f g : a ⟶ b} {φ : K.map f ⟶ K.map g} (l : c ⟶ d)
    {θ : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f ⟶ MZ.tensorHom T g} (h : Presents K r θ φ)
    {θ' : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) (MZ.tensorHom f l) ⟶
      MZ.tensorHom T (MZ.tensorHom g l)}
    (hθ : LegsComm (MZ.assocNat (𝟙 MZ.tensorUnit.unit) f l) (MZ.assocNat T g l)
      (MZ.tensor.map₂ (θ ×ₘ 𝟙 l)) θ')
    {ζ : K.map (MZ.tensorHom f l) ⟶ K.map (MZ.tensorHom g l)}
    (hζ : Transported K φ (𝟙 (K.map l)) ζ) : Presents K r θ' ζ := by
  obtain ⟨ρ, hr, hφ⟩ := h
  obtain ⟨ρ', hr'⟩ := exists_transported r (𝟙 (K.map (MZ.tensorHom g l)))
  obtain ⟨σ, hσ⟩ := exists_transported ρ (𝟙 (K.map l))
  obtain ⟨ξ, hξ⟩ := exists_transported (𝟙 (K.map (𝟙 MZ.tensorUnit.unit))) ζ
  have hid : Transported K (𝟙 (K.map g)) (𝟙 (K.map l)) (𝟙 _) := by
    have h := Transported.image (K := K) (𝟙 g) (𝟙 l)
    rwa [K.map₂_id, K.map₂_id, show 𝟙 g ×ₘ 𝟙 l = 𝟙 (g ×ₘ l) from rfl, MZ.tensor.map₂_id,
      K.map₂_id] at h
  have hθσ := (Transported.image (K := K) θ (𝟙 l)).comp hσ
  rw [K.map₂_id, Category.id_comp] at hθσ
  have h₁ := (K.mapSquare_legsComm hθ).comp (Transported.assocNat hr hσ hid hr')
  have h₂ := Transported.assocNat hφ hθσ hζ hξ
  refine ⟨ρ', hr', ?_⟩
  rwa [LegsComm.unique_right (SymBicatGeneral.isEquivalence_pseudofunctor_map K.toPseudofunctor
    (isEquivalence_app MZ.associator ((_, a), c))) h₁ h₂]

end Presents

namespace MatchedPoints

variable {m : MatchedPoints K K'}

/-- 2-morphisms match when a square carries them to matching ones. -/
theorem Matches.of_square {f g : a ⟶ b} {f' g' : c ⟶ d} {x : a ⟶ c} {x' : b ⟶ d}
    (hx : Bicategory.IsEquivalence x') {σ : f ≫ x' ≅ x ≫ f'} {τ : g ≫ x' ≅ x ≫ g'}
    {φ : K.map f ⟶ K.map g} {ψ : K.map f' ⟶ K.map g'} {φ' : K'.map f ⟶ K'.map g}
    {ψ' : K'.map f' ⟶ K'.map g'} (h : LegsComm (K.mapSquare σ) (K.mapSquare τ) φ ψ)
    (h' : LegsComm (K'.mapSquare σ) (K'.mapSquare τ) φ' ψ') (hψ : m.Matches ψ ψ') :
    m.Matches φ φ' := by
  obtain ⟨θ', h₁, h₂⟩ := hψ
  obtain ⟨θ, hθ⟩ := LegsComm.exists_left (SymBicatGeneral.isEquivalence_tensorHom
    MZ.toTensorAssociator ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩ hx)
    (MZ.tensorNat (Bicategory.idNat (𝟙 MZ.tensorUnit.unit)) σ)
    (MZ.tensorNat (Bicategory.idNat m.obj) τ) θ'
  exact ⟨θ, h₁.of_square hx h hθ, h₂.of_square hx h' hθ⟩

/-- Matching 2-morphisms tensored on the right with a 1-morphism match. -/
theorem Matches.tensorRight {f g : a ⟶ b} {φ : K.map f ⟶ K.map g} {φ' : K'.map f ⟶ K'.map g}
    (l : c ⟶ d) (h : m.Matches φ φ') {ζ : K.map (MZ.tensorHom f l) ⟶ K.map (MZ.tensorHom g l)}
    {ζ' : K'.map (MZ.tensorHom f l) ⟶ K'.map (MZ.tensorHom g l)}
    (hζ : Transported K φ (𝟙 (K.map l)) ζ) (hζ' : Transported K' φ' (𝟙 (K'.map l)) ζ') :
    m.Matches ζ ζ' := by
  obtain ⟨θ, h₁, h₂⟩ := h
  obtain ⟨θ', hθ⟩ := LegsComm.exists_right
    (Bicategory.Equivalence.appEquivalence MZ.associator ((MZ.tensorUnit.unit, a), c)) rfl
    (MZ.assocNat (𝟙 MZ.tensorUnit.unit) f l) (MZ.assocNat m.obj g l) (MZ.tensor.map₂ (θ ×ₘ 𝟙 l))
  exact ⟨θ', h₁.tensorRight l hθ hζ, h₂.tensorRight l hθ hζ'⟩

/-- **The transports of matching 2-morphisms match.** -/
theorem Matches.tensor {f g : a ⟶ b} {f' g' : c ⟶ d} {φ : K.map f ⟶ K.map g}
    {φ' : K'.map f ⟶ K'.map g} {ψ : K.map f' ⟶ K.map g'} {ψ' : K'.map f' ⟶ K'.map g'} {ζ ζ'}
    (h₁ : m.Matches φ φ') (h₂ : m.Matches ψ ψ') (hζ : Transported K φ ψ ζ)
    (hζ' : Transported K' φ' ψ' ζ') : m.Matches ζ ζ' := by
  obtain ⟨α, hα⟩ := exists_transported φ (𝟙 (K.map f'))
  obtain ⟨α', hα'⟩ := exists_transported φ' (𝟙 (K'.map f'))
  obtain ⟨β, hβ⟩ := exists_transported (𝟙 (K.map g)) ψ
  obtain ⟨β', hβ'⟩ := exists_transported (𝟙 (K'.map g)) ψ'
  obtain ⟨γ, hγ⟩ := exists_transported ψ (𝟙 (K.map g))
  obtain ⟨γ', hγ'⟩ := exists_transported ψ' (𝟙 (K'.map g))
  have e := hα.comp hβ
  have e' := hα'.comp hβ'
  rw [Category.comp_id, Category.id_comp] at e e'
  rw [hζ.unique e, hζ'.unique e']
  exact (h₁.tensorRight f' hα hα').comp (.of_square (isEquivalence_app Br.braiding (b, d))
    (hγ.bNat_right hβ) (hγ'.bNat_right hβ') (h₂.tensorRight g hγ hγ'))

end MatchedPoints

end FurtherProofs.EmergentFermions

end
