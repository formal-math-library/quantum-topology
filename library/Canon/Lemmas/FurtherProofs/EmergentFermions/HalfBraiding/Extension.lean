/-
Half-braidings of the span of a centralizer extend to all objects.
-/
import Canon.Lemmas.Bicategory.HomomorphismScalar
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.FromUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PointSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.SpanAdmits

/-!
# Extension of half-braidings from a span

Let `N` be a nondegenerate class of endomorphisms of the unit `I` of a connected fusion 2-category,
and `S` its centralizer. A half-braiding of an object `x` of the span of `S`, among the objects of
the span, has squares at the endomorphisms in `S`. The generating point of `x` gives squares at `N`.
Together they determine a half-braiding of `x` past all objects.

## Main results

* `FurtherProofs.EmergentFermions.exists_extension`: the extension.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits TensorCat HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

/-- An invertible 2-morphism of marked objects is one below. -/
def Restriction.isoBelow {R : Restriction MC} {X Y : R.Obj} {f g : X ⟶ Y} (e : f ≅ g) :
    Restriction.Hom.hom f ≅ Restriction.Hom.hom g :=
  ⟨Restriction.Cell.val e.hom, Restriction.Cell.val e.inv,
    congrArg Restriction.Cell.val e.hom_inv_id, congrArg Restriction.Cell.val e.inv_hom_id⟩

section Span

variable {S : ObjectProperty (EndMonoidal MC.tensorUnit.unit)} [S.IsMonoidal]
  [S.IsStableUnderRetracts]

/-- An endomorphism of the unit in `S`, as one in the span of `S`. -/
def spanEnd (b : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (hb : S b) :
    (span S).unitObj ⟶ (span S).unitObj :=
  ⟨b, SpanMark.prop_of_homMk_eq (S := S) (p := b) (p' := 𝟙 _ ≫ b ≫ 𝟙 _) hb
    (Ho.homMk_congr (λ_ _ ≪≫ ρ_ b))⟩

/-- The squares at `S` of a half-braiding among the presented objects. -/
def spanSquares {x : (span S).Obj} (h : TwoHalfBraiding (span S).monoidal x) :
    ClassTrans S (tensorLeftBy MC.toTensorAssociator x.obj)
      (tensorRightBy MC.toTensorAssociator x.obj)
      (Restriction.Hom.hom (h.app (span S).unitObj)) where
  square b hb := Restriction.isoBelow (h.squares (spanEnd b hb))
  naturality hc hd η := congrArg Restriction.Cell.val
    (h.braid.naturality_naturality (f := spanEnd _ hc) (g := spanEnd _ hd) ⟨η⟩)
  comp hc hd _ := congrArg Restriction.Cell.val
    (h.braid.naturality_comp_hom (spanEnd _ hc) (spanEnd _ hd))

end Span

variable {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- The tensor product with an object on the left is linear. -/
theorem isLinear_tensorLeftBy (hM : MC.IsLinear k) (a : M) :
    (tensorLeftBy MC.toTensorAssociator a).IsLinear k := by
  refine ⟨fun p q => ⟨fun {f g θ θ'} => ?_⟩, fun p q => ⟨fun {f g} θ r => ?_⟩⟩
  · have h := hM.map₂_add_smul_right (𝟙 (𝟙 a)) θ θ' 1
    rw [one_smul, one_smul] at h
    exact h
  · exact hM.map₂_smul_right r (𝟙 (𝟙 a)) θ

/-- The tensor product with an object on the right is linear. -/
theorem isLinear_tensorRightBy (hM : MC.IsLinear k) (a : M) :
    (tensorRightBy MC.toTensorAssociator a).IsLinear k := by
  refine ⟨fun p q => ⟨fun {f g θ θ'} => ?_⟩, fun p q => ⟨fun {f g} θ r => ?_⟩⟩
  · have h := hM.map₂_add_smul_left θ θ' (𝟙 (𝟙 a)) 1
    rw [one_smul, one_smul] at h
    exact h
  · exact hM.map₂_smul_left r θ (𝟙 (𝟙 a))

/-- **Extension of half-braidings.** A half-braiding among the objects presented in the centralizer
of a nondegenerate class `N` extends to all objects, and the generating point commutes with `N`. -/
theorem exists_extension [IsAlgClosed k] [CharZero k]
    [IsFusion k (EndMonoidal MC.tensorUnit.unit)] (hC : IsFusionTwoCategory k MC)
    (hconn : ∀ c : M, ¬ IsZero (𝟙 c) → ∃ f : MC.tensorUnit.unit ⟶ c, ¬ IsZero f)
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    (N S : ObjectProperty (EndMonoidal MC.tensorUnit.unit)) [IsFusionSubcategory k N]
    [S.IsMonoidal] [S.IsStableUnderRetracts]
    (hN : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      HasTrivialMugerCenter N.FullSubcategory)
    (hS : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      S = centralizer N)
    (u : TwoHalfBraiding MC MC.tensorUnit.unit) (x : (span S).Obj)
    (h : TwoHalfBraiding (span S).monoidal x) :
    ∃ h' : TwoHalfBraiding MC x.obj,
      CommutesWith N u.squares h'.squares x.mark.point ∧
        CommutesWith (MC := (span S).monoidal) ⊤
          (Restriction.halfBraiding h' (span_admits S x h')).squares h.squares (𝟙 x) := by
  have := hC.isLinear.toLocallyLinear
  have hM := hC.isFiniteSemisimpleTwoCategory
  obtain ⟨adj, s, hs⟩ := x.mark.exists_adjunction
  let r : PointRetraction MC.tensorUnit.unit x.obj := ⟨x.mark.point, x.mark.back, s, adj.counit, hs⟩
  obtain ⟨ε'⟩ := nonempty_app_lApp_iso h
  let ε : Restriction.Hom.hom (h.app (span S).unitObj) ≫ MC.tensorUnit.lApp x.obj ≅
      MC.tensorUnit.rApp x.obj := Restriction.isoBelow ε'
  have hr : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      centralizer N (r.point ≫ r.back) := by
    rw [← hS]
    exact x.mark.mem
  obtain ⟨σ, γ, hγ⟩ := exists_classTrans_of_point θ u r ε hr
  obtain ⟨ω, hωN, hωS⟩ := exists_classTrans_top θ N S hN hS
    (isLinear_tensorLeftBy hC.isLinear x.obj) (isLinear_tensorRightBy hC.isLinear x.obj) σ
    (spanSquares h) fun n b hn hb =>
      pasteOver_comm_of_point θ u r γ (σ.square n hn) (hγ n hn) _
  obtain ⟨h', e, he⟩ := exists_twoHalfBraiding_of_pointTrans
    (fun y => (Reduction.exists_pointRetraction_of_connected hM _ hconn y).choose)
    (fun a b => by have := (hM.isFiniteSemisimple a b).1; infer_instance) ω.pointTrans ⟨ε⟩
  refine ⟨h', ⟨whiskerLeftIso _ e ≪≫ γ, fun p hp => ?_⟩, ⟨Restriction.iso
    (whiskerLeftIso _ e.symm ≪≫ idCell h'.app MC.tensorUnit.unit),
      fun p _ => Restriction.Cell.ext ?_⟩⟩
  · have h₁ : SquareComm (h'.squares p) (ω.square p trivial) e.hom e.hom := he p
    rw [hωN p hp] at h₁
    exact (h₁.whiskerLeft (MC.tensorInterchange x.mark.point p).symm).comp (hγ p hp)
  · have h₁ : SquareComm (h'.squares p.hom) (ω.square p.hom trivial) e.hom e.hom := he p.hom
    rw [hωS p.hom (SpanMark.prop_of_homMk_eq p.mem
      (Ho.homMk_congr (λ_ _ ≪≫ ρ_ p.hom).symm))] at h₁
    exact ((h₁.inv e e).whiskerLeft (MC.tensorInterchange (𝟙 x.obj) p.hom).symm).comp
      (cellNatural_idCell h'.squares p.hom)

end FurtherProofs.EmergentFermions

end
