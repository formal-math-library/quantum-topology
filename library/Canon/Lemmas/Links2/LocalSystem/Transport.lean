import Canon.Published2.LocalSystem.EtaleSection
import Canon.Published2.LocalSystem.Transport

/-!
# Parallel transport in a locally constant sheaf: first properties
-/

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf

universe u v w

namespace Published2.LocalSystem

variable {X : TopCat.{v}} {C : Type u} [Category.{v} C] {CC : C → Type v} {FC : C → C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] [Limits.HasColimits.{v} C]
  {F : X.Presheaf C} (hF : IsCoveringMap (EtaleSpace.base (F := F)))

/-- The monodromy of the étalé space is parallel transport of the germs. -/
theorem monodromy_eq {x y : X} (γ : Path.Homotopic.Quotient x y) (g : ToType (F.stalk x)) :
    hF.monodromy γ ⟨⟨x, g⟩, rfl⟩ = ⟨⟨y, transport hF γ g⟩, rfl⟩ := by
  have h : transport hF γ g = (show (hF.monodromy γ ⟨⟨x, g⟩, rfl⟩).1.base = y from
    (hF.monodromy γ ⟨⟨x, g⟩, rfl⟩).2) ▸ (hF.monodromy γ ⟨⟨x, g⟩, rfl⟩).1.germ := rfl
  rw [h]
  generalize hF.monodromy γ ⟨⟨x, g⟩, rfl⟩ = e
  obtain ⟨⟨z, g⟩, rfl⟩ := e
  rfl

theorem transport_refl (x : X) : transport hF (.refl x) = .refl (ToType (F.stalk x)) := by
  ext g
  have h := (monodromy_eq hF (.refl x) g).symm.trans (congrFun hF.monodromy_refl _)
  simpa using congrArg Subtype.val h

theorem transport_trans {x y z : X} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) :
    transport hF (γ.trans δ) = (transport hF γ).trans (transport hF δ) := by
  ext g
  have h := (monodromy_eq hF (γ.trans δ) g).symm.trans ((hF.monodromy_trans_apply γ δ _).trans
    ((congrArg (hF.monodromy δ) (monodromy_eq hF γ g)).trans (monodromy_eq hF δ _)))
  simpa using congrArg Subtype.val h

/-- A path in the étalé space goes from a germ to its image under parallel transport along the path
below. -/
theorem transport_eq_of_lift {x y : X} (γ : Path x y) (Γ : C(unitInterval, F.EtaleSpace))
    (hΓ : ∀ t, (Γ t).base = γ t) (g : ToType (F.stalk x)) (h₀ : Γ 0 = ⟨x, g⟩)
    (h : ToType (F.stalk y)) (h₁ : Γ 1 = ⟨y, h⟩) : transport hF (.mk γ) g = h := by
  have e : Γ = hF.liftPath γ ⟨x, g⟩ γ.source := (hF.eq_liftPath_iff' γ.source).2 ⟨funext hΓ, h₀⟩
  have e' : (⟨y, transport hF (.mk γ) g⟩ : F.EtaleSpace) = ⟨y, h⟩ :=
    (congrArg Subtype.val (monodromy_eq hF (.mk γ) g)).symm.trans
      ((congrArg (· 1) e).symm.trans h₁)
  simpa using e'

/-- The germs of one section are carried to each other along the paths inside its domain. -/
theorem transport_germ [Limits.PreservesFilteredColimits (forget C)] {U : Opens X}
    (s : ToType (F.obj (op U))) {x y : X} (hx : x ∈ U) (hy : y ∈ U) (γ : Path x y)
    (hγ : ∀ t, γ t ∈ U) : transport hF (.mk γ) (F.germ U x hx s) = F.germ U y hy s :=
  transport_eq_of_lift hF γ ((etaleSection s).comp ⟨_, γ.continuous.subtype_mk hγ⟩)
    (fun _ => rfl) _
    (congrArg (etaleSection s) (Subtype.ext γ.source : (⟨γ 0, hγ 0⟩ : U) = ⟨x, hx⟩)) _
    (congrArg (etaleSection s) (Subtype.ext γ.target : (⟨γ 1, hγ 1⟩ : U) = ⟨y, hy⟩))

end Published2.LocalSystem
