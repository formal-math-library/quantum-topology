/-
The completion of a linear Gray category is a dense extension in which idempotents split.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Dense
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Completion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Free

/-!
# The completion is dense

A linear Gray category is embedded in its completion: the embedding is bijective on 2-morphisms, and
the 1-morphisms between objects of the linear Gray category and all objects are retracts.

* `FurtherProofs.GrayCategories.isIdempotentComplete_completion`: the idempotents of 1-morphisms
  of the completion split.
* `FurtherProofs.GrayCategories.isDenseEmbedding_completionInclusion`: the inclusion is a dense
  embedding.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

open MultifusionClassification (IsDenseEmbedding)

variable {k : Type w} [Field k] {ι : Type}

namespace Summand

variable {B : LinearTwoCat.{w, u} k}

/-- Idempotent 2-morphisms between summands split. -/
theorem isIdempotentComplete (P Q : Summand B) : IsIdempotentComplete (Hom P Q) where
  idempotents_split F e he := by
    have h : e.1 ≫ e.1 = e.1 := congrArg Subtype.val he
    exact ⟨⟨F.obj, e.1, h, Hom.left_val e, Hom.right_val e⟩, ⟨e.1, h, e.2.2⟩, ⟨e.1, e.2.1, h⟩,
      Subtype.ext h, Subtype.ext h⟩

/-- A 1-morphism of summands between objects of `B` is a retract of a 1-morphism of `B`. -/
def retractWhole {x y : B} (F : Hom (whole x) (whole y)) : Retract F (Hom.whole F.obj) where
  i := ⟨F.idem, F.idem_comp, Category.comp_id _⟩
  r := ⟨F.idem, Category.id_comp _, F.idem_comp⟩
  retract := Subtype.ext F.idem_comp

/-- The inclusion of a summand in the object. -/
abbrev toWhole (P : Summand B) : Hom P (whole P.obj) where
  obj := P.one
  idem := P.idem
  idem_comp := P.idem_comp
  left := P.idem_horiz
  right := horiz_arr_id _

/-- The projection of the object to a summand. -/
abbrev ofWhole (P : Summand B) : Hom (whole P.obj) P where
  obj := P.one
  idem := P.idem
  idem_comp := P.idem_comp
  left := arr_id_horiz _
  right := P.idem_horiz

/-- A summand is a retract of the object. -/
theorem toWhole_comp_ofWhole (P : Summand B) : (toWhole P).comp (ofWhole P) = Hom.one P :=
  Hom.ext_cell ((Hom.cell_comp_idem _ _).trans P.idem_horiz)

/-- The inclusion of a linear Gray category in its summands is a dense embedding. -/
theorem isDenseEmbedding_inclusion (D : LinearGrayCat.{w, u} k ι) :
    IsDenseEmbedding (inclusion.app D) where
  faithful _ _ := ⟨fun h => congrArg Subtype.val h⟩
  full _ _ := ⟨fun θ => ⟨θ.1, rfl⟩⟩
  exists_retract h := ⟨_, ⟨retractWhole h⟩⟩
  exists_retract_id P := ⟨_, toWhole P, ofWhole P,
    ⟨Retract.ofIso (eqToIso (toWhole_comp_ofWhole P).symm)⟩⟩

end Summand

namespace Splitting

variable {B : LinearTwoCat.{w, u} k}

/-- The bimodule of a 1-morphism of `B` has the same underlying 1-morphism. -/
theorem car_eq_whole {x y : B} (F : Hom (whole x) (whole y)) :
    F.car = (Hom.whole F.head).car :=
  F.car_eq.trans (Strict.comp_id F.head)

/-- A bimodule over trivial monads is isomorphic to a 1-morphism of `B`. -/
def isoWhole {x y : B} (F : Hom (whole x) (whole y)) : F ≅ Hom.whole F.head where
  hom := ⟨eqToHom (car_eq_whole F), isRightLinear_whole (car_eq_whole F) rfl _,
    isLeftLinear_whole (F.lft_eq.trans (Strict.id_comp F.tail)) rfl _⟩
  inv := ⟨eqToHom (car_eq_whole F).symm, isRightLinear_whole rfl (car_eq_whole F) _,
    isLeftLinear_whole rfl (F.lft_eq.trans (Strict.id_comp F.tail)) _⟩
  hom_inv_id := Subtype.ext (eqToHom_trans (car_eq_whole F) (car_eq_whole F).symm)
  inv_hom_id := Subtype.ext (eqToHom_trans (car_eq_whole F).symm (car_eq_whole F))

/-- The inclusion of a linear Gray category in its splittings is a dense embedding. -/
theorem isDenseEmbedding_inclusion (D : LinearGrayCat.{w, u} k ι) :
    IsDenseEmbedding (inclusion.app D) where
  faithful _ _ := ⟨fun h => congrArg Subtype.val h⟩
  full _ _ := ⟨fun θ => ⟨θ.1, rfl⟩⟩
  exists_retract h := ⟨_, ⟨Retract.ofIso (isoWhole h)⟩⟩
  exists_retract_id P := by
    obtain ⟨s, hs⟩ := P.exists_section
    exact ⟨P.obj, P.forget, P.free, ⟨⟨s, P.counit, hs⟩⟩⟩

end Splitting

/-- The inclusion of a linear Gray category in its completion is a dense embedding. -/
theorem isDenseEmbedding_completionInclusion (D : LinearGrayCat.{w, u} k ι) :
    IsDenseEmbedding (completionInclusion.app D) :=
  (Summand.isDenseEmbedding_inclusion D).comp
    ((Splitting.isDenseEmbedding_inclusion _).comp (Summand.isDenseEmbedding_inclusion _))

/-- The idempotent 2-morphisms of the completion split. -/
theorem isIdempotentComplete_completion (D : LinearGrayCat.{w, u} k ι) {i j : ι}
    (x y : (completion.obj D).hom i j) : IsIdempotentComplete (x ⟶ y) :=
  Summand.isIdempotentComplete x y

end FurtherProofs.GrayCategories
