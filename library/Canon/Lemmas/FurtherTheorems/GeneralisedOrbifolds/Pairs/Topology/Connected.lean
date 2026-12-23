/-
Connected morphisms of the bordism category.
-/
import Canon.Bordism.Category
import Canon.Lemmas.Bordism.EuclideanDomain

/-!
# Connected morphisms of the bordism category

## Main definitions

* `BordismB.Hom.IsConnected`: the class of a connected bordism.
-/

noncomputable section

namespace BordismB.Hom

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The class of a connected bordism. -/
def IsConnected (f : M ⟶ N) : Prop :=
  ∃ W : BordismB M N, mk W = f ∧ ConnectedSpace W.carrier

/-- All bordisms of a connected class are connected. -/
theorem isConnected_mk {W : BordismB M N} :
    IsConnected (mk W : M ⟶ N) ↔ ConnectedSpace W.carrier :=
  ⟨fun ⟨_, h, _⟩ => (mk_eq_mk_iff.1 h).connectedSpace, fun h => ⟨W, rfl, h⟩⟩

end BordismB.Hom

end
