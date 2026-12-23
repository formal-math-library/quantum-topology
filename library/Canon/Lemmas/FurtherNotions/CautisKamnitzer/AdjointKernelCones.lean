/-
The cones of the counit and of the unit at a cap, by the kernel of a cup.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.UnitCone
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.KernelConvolutions

/-!
# The cones of the counit and of the unit at a cap

The kernels `G` of a cap and `F` of a cup satisfy `G_R = F[-1]{1}` and `G_L = F[1]{-1}`: the
convolutions with these kernels are the right and the left adjoint of that with `G`.  So the cones
of the counit and of the unit at `G` are those of maps between composites of `G` and `F` and the
diagonal.

## Main results

* `CautisKamnitzer.isCounitCone_iff`, `CautisKamnitzer.isUnitCone_iff`: any adjunction gives the
  same cones.
* `CautisKamnitzer.exists_isCounitCone_capKernel_iff`,
  `CautisKamnitzer.exists_isUnitCone_capKernel_iff`: the cones at a cap.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

open FurtherTheory EquivariantSheaf FurtherNotions.EquivariantSheaf

open FurtherNotions.CautisKamnitzer (exists_iso_counit exists_iso_unit)

open StatementNotions.CautisKamnitzer (ofSheafToModules)

namespace CautisKamnitzer

/-- Isomorphic maps have the same cones. -/
theorem exists_distTriang_of_comm {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {x y z x' y' : C}
    {f : x ⟶ y} {g : y ⟶ z} {h : z ⟶ x⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (a : x' ≅ x) (b : y' ≅ y) {f' : x' ⟶ y'} (comm : f' ≫ b.hom = a.hom ≫ f) :
    ∃ (g' : y' ⟶ z) (h' : z ⟶ x'⟦(1 : ℤ)⟧), Triangle.mk f' g' h' ∈ distTriang C :=
  ⟨b.hom ≫ g, h ≫ (shiftFunctor C (1 : ℤ)).map a.inv, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ a b (Iso.refl z) comm
      (show (b.hom ≫ g) ≫ 𝟙 z = b.hom ≫ g by simp)
      (show (h ≫ (shiftFunctor C (1 : ℤ)).map a.inv) ≫ (shiftFunctor C (1 : ℤ)).map a.hom =
        𝟙 z ≫ h by simp [← Functor.map_comp]))⟩

attribute [local instance] wordOrder

section Cones

variable {d : ℤ} {w : Fin 2 → ℤ} {N a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
  {P : BoundedDerived ((chartDiagram ha d w).prod (chartDiagram hb d w))}
  {Q : BoundedDerived ((chartDiagram hb d w).prod (chartDiagram ha d w))}
  {C : BoundedDerived ((chartDiagram hb d w).prod (chartDiagram hb d w))}

/-- **`IsCounitCone`: the cones of the counit** are those of any adjunction between the convolutions
with `P` and with another kernel. -/
theorem isCounitCone_iff
    (γ : (convolve P : BoundedDerived ((chartDiagram hb d w).prod _) ⥤ _) ⊣ convolve Q) :
    IsCounitCone P C ↔
      ∃ (g : ofSheaf (diagonalSheaf hb d w) (isCoherent_diagonalSheaf hb d w) 0 0 ⟶ C) (h : _),
        Triangle.mk (γ.counit.app _) g h ∈ distTriang _ := by
  refine ⟨fun ⟨_, γ', g, h, hT⟩ => ?_, fun ⟨g, h, hT⟩ => ⟨Q, γ, g, h, hT⟩⟩
  obtain ⟨i, hi⟩ := exists_iso_counit γ γ' (Iso.refl _)
    (ofSheaf (diagonalSheaf hb d w) (isCoherent_diagonalSheaf hb d w) 0 0)
  exact exists_distTriang_of_comm hT i (Iso.refl _) ((Category.comp_id _).trans hi.symm)

/-- **`IsUnitCone`: the cones of the unit** are those of any adjunction between the convolutions
with another kernel and with `P`. -/
theorem isUnitCone_iff
    (τ : (convolve Q : BoundedDerived ((chartDiagram hb d w).prod _) ⥤ _) ⊣ convolve P) :
    IsUnitCone P C ↔
      ∃ (g : _ ⟶ C) (h : C ⟶ (ofSheaf (diagonalSheaf hb d w) (isCoherent_diagonalSheaf hb d w) 0
        0)⟦(1 : ℤ)⟧), Triangle.mk (τ.unit.app _) g h ∈ distTriang _ := by
  refine ⟨fun ⟨_, τ', g, h, hT⟩ => ?_, fun ⟨g, h, hT⟩ => ⟨Q, τ, g, h, hT⟩⟩
  obtain ⟨i, hi⟩ := exists_iso_unit τ τ' (Iso.refl _)
    (ofSheaf (diagonalSheaf hb d w) (isCoherent_diagonalSheaf hb d w) 0 0)
  exact exists_distTriang_of_comm hT (Iso.refl _) i (hi.trans (Category.id_comp _).symm)

end Cones

variable {w : Fin 2 → ℤ} {N n : ℕ} {hn : n + 2 ≤ N} {hn' : n ≤ N} {i : Fin (n + 1)}

/-- The kernel of a cup, shifted and twisted, as a complex of modules. -/
def shiftTwistCupToModules {m t k : ℤ} (hm : -m = i + 1) (ht : -t = k) (s : ℤ) :
    (toModules _).obj ((twist t).obj
        ((ofSheaf (cupSheaf hn' 2 w hn i) (isCoherent_cupSheaf hn' 2 w hn i) 0 m)⟦s⟧)) ≅
      (shiftTwist _ s k).obj (cupKernel w hn hn' i) :=
  let Z := (chartDiagram hn 2 w).prod (chartDiagram hn' 2 w)
  (twistToModules t ≪≫ Functor.isoWhiskerLeft _ (eqToIso (congrArg Z.derivedTwist ht))).app _ ≪≫
    (Z.derivedTwist k).mapIso (((toModules Z).commShiftIso s).app _ ≪≫
      (shiftFunctor _ s).mapIso (ofSheafToModules _ _ 0 m ≪≫ eqToIso (by rw [hm]; rfl)))

section Sheaves

variable {d k m t : ℤ} (hd : d = 2) (hk : k = i) (hm : -m = i + 1)

include hd hk hm

/-- The right adjoint of the convolution with a cap is that with a cup, in terms of sheaves. -/
theorem nonempty_adjunction_cap_cup (ht : t = -1) :
    Nonempty (convolve (X := chartDiagram hn d w)
        (ofSheaf (capSheaf hn' d w hn i) (isCoherent_capSheaf hn' d w hn i) 0 k) ⊣
      convolve ((twist t).obj
        ((ofSheaf (cupSheaf hn' d w hn i) (isCoherent_cupSheaf hn' d w hn i) 0 m)⟦(-1 : ℤ)⟧))) := by
  subst hd hk ht
  obtain ⟨_, _, adj, -⟩ := exists_adjunction_capKernel_convolution w hn hn' i
  obtain ⟨γ, -⟩ := exists_adjunction_convolve (ofSheafToModules _ _ _ _)
    (shiftTwistCupToModules hm (neg_neg 1) (-1)) adj
  exact ⟨γ⟩

/-- The left adjoint of the convolution with a cap is that with a cup, in terms of sheaves. -/
theorem nonempty_adjunction_cup_cap (ht : t = 1) :
    Nonempty (convolve (X := chartDiagram hn d w) ((twist t).obj
        ((ofSheaf (cupSheaf hn' d w hn i) (isCoherent_cupSheaf hn' d w hn i) 0 m)⟦(1 : ℤ)⟧)) ⊣
      convolve (ofSheaf (capSheaf hn' d w hn i) (isCoherent_capSheaf hn' d w hn i) 0 k)) := by
  subst hd hk ht
  obtain ⟨_, _, adj, -⟩ := exists_adjunction_convolution_capKernel w hn hn' i
  obtain ⟨γ, -⟩ := exists_adjunction_convolve (shiftTwistCupToModules hm rfl 1)
    (ofSheafToModules _ _ _ _) adj
  exact ⟨γ⟩

end Sheaves

/-- **`IsCounitCone` at a cap**: the kernel `G` of a cap has `G_R = F[-1]{1}` for the kernel `F` of
the cup, so its cones of the counit are those of `G * F[-1]{1} ⟶ 𝒪_Δ`. -/
theorem exists_isCounitCone_capKernel_iff :
    ∃ γ : (convolve (TangleKernel.capKernel (-1) w hn' hn rfl i) :
          BoundedDerived ((chartDiagram hn (-2 * -1) w).prod _) ⥤ _) ⊣
        convolve ((EquivariantSheaf.twist (-1 * 1)).obj
          ((TangleKernel.cupKernel (-1) w hn hn' rfl i)⟦(-1 : ℤ)⟧)),
      ∀ C, IsCounitCone (TangleKernel.capKernel (-1) w hn' hn rfl i) C ↔
        ∃ (g : _ ⟶ C) (h : _), Triangle.mk
          (γ.counit.app (TangleKernel.diagonalKernel (-1) w hn)) g h ∈ distTriang _ := by
  obtain ⟨γ⟩ := nonempty_adjunction_cap_cup (hn := hn) (hn' := hn') (w := w) (i := i)
    (d := -2 * -1) (k := -1 * -i) (m := -1 * (i + 1)) (t := -1 * 1) (by norm_num) (by ring)
    (by ring) (by norm_num)
  exact ⟨γ, fun C => isCounitCone_iff γ⟩

/-- **`IsUnitCone` at a cap**: the kernel `G` of a cap has `G_L = F[1]{-1}` for the kernel `F` of
the cup, so the cones of the unit are those of `𝒪_Δ ⟶ G * F[1]{-1}`. -/
theorem exists_isUnitCone_capKernel_iff :
    ∃ τ : (convolve ((EquivariantSheaf.twist (-1 * -1)).obj
          ((TangleKernel.cupKernel (-1) w hn hn' rfl i)⟦(1 : ℤ)⟧)) :
          BoundedDerived ((chartDiagram hn (-2 * -1) w).prod _) ⥤ _) ⊣
        convolve (TangleKernel.capKernel (-1) w hn' hn rfl i),
      ∀ C, IsUnitCone (TangleKernel.capKernel (-1) w hn' hn rfl i) C ↔
        ∃ (g : _ ⟶ C) (h : _), Triangle.mk
          (τ.unit.app (TangleKernel.diagonalKernel (-1) w hn)) g h ∈ distTriang _ := by
  obtain ⟨τ⟩ := nonempty_adjunction_cup_cap (hn := hn) (hn' := hn') (w := w) (i := i)
    (d := -2 * -1) (k := -1 * -i) (m := -1 * (i + 1)) (t := -1 * -1) (by norm_num) (by ring)
    (by ring) (by norm_num)
  exact ⟨τ, fun C => isUnitCone_iff τ⟩

end CautisKamnitzer

end
