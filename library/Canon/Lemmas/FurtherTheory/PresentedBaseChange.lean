/-
Extending the scalars of a presented 2-category from the integers.
-/
import Canon.Bicategory.Presented.Graded
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Base change of presented 2-categories

A presentation of a linear 2-category with relations that have integral coefficients makes sense
over every commutative ring `k`: the relations are carried along `ℤ → k`. The 2-morphisms of the
2-category presented over `k` are obtained from those over `ℤ` by extension of scalars, degree by
degree.

* `FurtherTheory.PresentedBaseChange.toRing`: the map on combinations of diagrams.
* `FurtherTheory.PresentedBaseChange.relationsOver`: the relations over `k`.
* `FurtherTheory.PresentedBaseChange.homOver`: the map on 2-morphisms, with its universal
  property `existsUnique_lift_homOver`, and `degree_eq_span` for the homogeneous parts.
-/

universe u₁ u₂ u₃ u₄ u₅

open PresentedBicategory

noncomputable section

namespace FurtherTheory.PresentedBaseChange

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} (k : Type u₄) [CommRing k]
variable (act : L → X → X) (reg : G → X) (dom cod : G → List L)

/-- A combination of diagrams with integral coefficients read with coefficients in `k`. -/
def toRing : PreCell ℤ L G →+* PreCell k L G :=
  (FreeAlgebra.lift ℤ (FreeAlgebra.ι k : Layer L G → PreCell k L G)).toRingHom

/-- A layer is sent to the same layer. -/
@[simp]
theorem toRing_ι (l : Layer L G) : toRing k (FreeAlgebra.ι ℤ l) = FreeAlgebra.ι k l :=
  FreeAlgebra.lift_ι_apply _ _

/-- A diagram is sent to the same diagram. -/
theorem toRing_prod (d : List (Layer L G)) :
    toRing k (d.map (FreeAlgebra.ι ℤ)).prod = (d.map (FreeAlgebra.ι k)).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun l _ => toRing_ι k l)

/-- Reading over the integers changes nothing. -/
theorem toRing_int (m : PreCell ℤ L G) : toRing ℤ m = m := by
  induction m using FreeAlgebra.induction with
  | grade0 c => simp
  | grade1 l => simp
  | mul a b ha hb => rw [map_mul, ha, hb]
  | add a b ha hb => rw [map_add, ha, hb]

/-- Reading over `k` commutes with writing words beside diagrams. -/
theorem toRing_whisk (u v : List L) (m : PreCell ℤ L G) :
    toRing k (whisk ℤ u v m) = whisk k u v (toRing k m) := by
  induction m using FreeAlgebra.induction with
  | grade0 c => simp
  | grade1 l => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The relations over `k`: the integral relations that are combinations of diagrams between
their two words, read with coefficients in `k`. -/
def relationsOver (R : X → List L → List L → Set (PreCell ℤ L G)) (a : X) (x y : List L) :
    Set (PreCell k L G) :=
  toRing k '' {ρ | ρ ∈ R a x y ∧ ρ ∈ cells ℤ act reg dom cod a x y}

variable {k act reg dom cod} {R : X → List L → List L → Set (PreCell ℤ L G)} {a : X}
  {x y : List L}

/-- Combinations of diagrams stay such combinations over `k`. -/
theorem toRing_mem_cells {m : PreCell ℤ L G} (hm : m ∈ cells ℤ act reg dom cod a x y) :
    toRing k m ∈ cells k act reg dom cod a x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [toRing_prod]
    exact prod_mem_cells hd
  | zero => simp
  | add m n _ _ hm hn => rw [map_add]; exact add_mem hm hn
  | smul c m _ hm =>
    refine (congrArg (· ∈ _) ((congrArg (toRing k) (int_smul_eq_zsmul
      (inferInstance : Module ℤ (PreCell ℤ L G)) c m)).trans (map_zsmul _ c m))).mpr ?_
    exact zsmul_mem hm c

/-- Homogeneous combinations of diagrams stay homogeneous over `k`. -/
theorem toRing_mem_homogeneousPart {gdeg : G → ℤ} {n : ℤ} {m : PreCell ℤ L G}
    (hm : m ∈ PreCell.homogeneousPart ℤ gdeg n) :
    toRing k m ∈ PreCell.homogeneousPart k gdeg n := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    rw [toRing_prod]
    exact prod_mem_homogeneousPart d
  | zero => simp
  | add m n _ _ hm hn => rw [map_add]; exact add_mem hm hn
  | smul c m _ hm =>
    refine (congrArg (· ∈ _) ((congrArg (toRing k) (int_smul_eq_zsmul
      (inferInstance : Module ℤ (PreCell ℤ L G)) c m)).trans (map_zsmul _ c m))).mpr ?_
    exact zsmul_mem hm c

/-- Relations stay relations over `k`. -/
theorem toRing_mem_ideal {m : PreCell ℤ L G} (hm : m ∈ ideal ℤ act reg dom cod R a x y) :
    toRing k m ∈
      ideal k act reg dom cod (relationsOver k act reg dom cod R) a x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := hm
    refine Submodule.subset_span ⟨u, v, x', y', toRing k ρ, toRing k α, toRing k β, ?_,
      toRing_mem_cells hρ, toRing_mem_cells hα, toRing_mem_cells hβ, by
        simp [toRing_whisk]⟩
    refine hR.imp (fun h => ⟨ρ, ⟨h, hρ⟩, rfl⟩) ?_
    rintro ⟨p, g, q, g', r, h₁, h₂, rfl⟩
    exact ⟨p, g, q, g', r, h₁, h₂, by simp⟩
  | zero => simp
  | add m n _ _ hm hn => rw [map_add]; exact add_mem hm hn
  | smul c m _ hm =>
    refine (congrArg (· ∈ _) ((congrArg (toRing k) (int_smul_eq_zsmul
      (inferInstance : Module ℤ (PreCell ℤ L G)) c m)).trans (map_zsmul _ c m))).mpr ?_
    exact zsmul_mem hm c

variable (k act reg dom cod R a x y) in
/-- A 2-morphism over `ℤ` as a 2-morphism over `k`. -/
def homOver : Hom₂ ℤ act reg dom cod R a x y →+
    Hom₂ k act reg dom cod (relationsOver k act reg dom cod R) a x y :=
  QuotientAddGroup.lift _
    ({ toFun := fun m => Hom₂.mk _ (toRing k m.1) (toRing_mem_cells m.2)
       map_zero' := Hom₂.mk_congr (map_zero _)
       map_add' := fun _ _ => Hom₂.mk_congr (map_add _ _ _) } :
      ↥(cells ℤ act reg dom cod a x y) →+ _)
    fun _ hm => Hom₂.mk_eq_zero_iff.2 (toRing_mem_ideal hm)

/-- The value on the class of a combination of diagrams. -/
theorem homOver_mk {m : PreCell ℤ L G} (hm : m ∈ cells ℤ act reg dom cod a x y) :
    homOver k act reg dom cod R a x y (Hom₂.mk R m hm) =
      Hom₂.mk _ (toRing k m) (toRing_mem_cells hm) :=
  rfl

/-- The basis of the free algebra consists of the diagrams. -/
theorem basis_ofList (d : List (Layer L G)) :
    FreeAlgebra.basisFreeMonoid k (Layer L G) (FreeMonoid.ofList d) =
      (d.map (FreeAlgebra.ι k)).prod := by
  simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
      FreeMonoid.lift_apply]

/-- A 2-morphism over `k` is a combination of images of integral ones. -/
theorem span_range_homOver :
    Submodule.span k (Set.range (homOver k act reg dom cod R a x y)) = ⊤ := by
  refine eq_top_iff.2 fun η _ => ?_
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact Submodule.subset_span ⟨Hom₂.mk R _ (prod_mem_cells hd),
      (homOver_mk _).trans (Hom₂.mk_congr (toRing_prod k d))⟩
  | zero => rw [Hom₂.mk_zero]; exact Submodule.zero_mem _
  | add m n hm hn ihm ihn => rw [Hom₂.mk_add hm hn]; exact add_mem (ihm trivial) (ihn trivial)
  | smul c m hm ih => rw [Hom₂.mk_smul c hm]; exact Submodule.smul_mem _ c (ih trivial)

/-- **Extension of scalars**: additive maps out of the integral 2-morphisms into a `k`-module
are the `k`-linear maps out of the 2-morphisms over `k`. -/
theorem existsUnique_lift_homOver {M : Type u₅} [AddCommGroup M] [Module k M]
    (f : Hom₂ ℤ act reg dom cod R a x y →+ M) :
    ∃! g : Hom₂ k act reg dom cod (relationsOver k act reg dom cod R) a x y →ₗ[k] M,
      ∀ η, g (homOver k act reg dom cod R a x y η) = f η := by
  classical
  let G₀ : PreCell k L G →ₗ[k] M := (FreeAlgebra.basisFreeMonoid k (Layer L G)).constr k fun w =>
    if h : IsDiag act reg dom cod a x y w.toList then
      f (Hom₂.mk R _ (prod_mem_cells h)) else 0
  have hG : ∀ (m : PreCell ℤ L G) (hm : m ∈ cells ℤ act reg dom cod a x y),
      G₀ (toRing k m) = f (Hom₂.mk R m hm) := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨d, hd, rfl⟩ := hm
      rw [toRing_prod, ← basis_ofList (k := k)]
      exact (Module.Basis.constr_basis _ k _ _).trans (dif_pos hd)
    | zero => rw [map_zero, map_zero, Hom₂.mk_zero, map_zero]
    | add m n hm hn ihm ihn => rw [map_add, map_add, ihm, ihn, Hom₂.mk_add hm hn, map_add]
    | smul c m hm ih =>
      refine ((congrArg G₀ ((congrArg (toRing k) (int_smul_eq_zsmul
        (inferInstance : Module ℤ (PreCell ℤ L G)) c m)).trans (map_zsmul _ c m))).trans
        ((map_zsmul G₀ c _).trans (ih ▸ (map_zsmul f c _).symm))).trans (congrArg f ?_)
      exact ((int_smul_eq_zsmul (inferInstance :
        Module ℤ (Hom₂ ℤ act reg dom cod R a x y)) c (Hom₂.mk R m hm)).symm).trans
        (Hom₂.mk_smul c hm).symm
  have key : ∀ (u v x' y' : List L) (ρ : PreCell ℤ L G) (α β : PreCell k L G),
      ρ ∈ ideal ℤ act reg dom cod R (wordAct act v a) x' y' →
      α ∈ cells k act reg dom cod a x (u ++ x' ++ v) →
      β ∈ cells k act reg dom cod a (u ++ y' ++ v) y →
        G₀ (α * toRing k (whisk ℤ u v ρ) * β) = 0 := by
    intro u v x' y' ρ α β hρ hα hβ
    induction hα using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h h' => rw [add_mul, add_mul, map_add, h, h', add_zero]
    | smul c _ _ h => rw [smul_mul_assoc, smul_mul_assoc, map_smul, h, smul_zero]
    | mem α hα =>
      obtain ⟨d, hd, rfl⟩ := hα
      induction hβ using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ h h' => rw [mul_add, map_add, h, h', add_zero]
      | smul c _ _ h => rw [mul_smul_comm, map_smul, h, smul_zero]
      | mem β hβ =>
        obtain ⟨e, he, rfl⟩ := hβ
        have hI := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' (prod_mem_cells hd)
          (whisk_mem_ideal u v hρ)) (prod_mem_cells he)
        rw [← toRing_prod k d, ← toRing_prod k e, ← map_mul, ← map_mul,
          hG _ (ideal_le_cells _ _ _ hI), Hom₂.mk_eq_zero_iff.2 hI, map_zero]
  have hker : (ideal k act reg dom cod (relationsOver k act reg dom cod R) a x y).comap
      (cells k act reg dom cod a x y).subtype ≤
        LinearMap.ker (G₀ ∘ₗ (cells k act reg dom cod a x y).subtype) := by
    rw [LinearMap.ker_comp]
    refine Submodule.comap_mono ?_
    rw [ideal, Submodule.span_le]
    rintro m ⟨u, v, x', y', ρ, α, β, hR, -, hα, hβ, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hR with ⟨ρ₀, ⟨hR, hc⟩, rfl⟩ | ⟨p, g, q, g', r, h₁, h₂, rfl⟩
    · rw [← toRing_whisk]
      exact key u v x' y' ρ₀ α β (mem_ideal_of_mem hR hc) hα hβ
    · have h := key u v x' y' _ α β (mem_ideal_of_mem_exch ⟨p, g, q, g', r, h₁, h₂, rfl⟩) hα hβ
      simpa [toRing_whisk] using h
  refine ⟨Submodule.liftQ _ (G₀ ∘ₗ (cells k act reg dom cod a x y).subtype) hker, fun η => ?_,
    fun g hg => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
    exact hG m hm
  · refine LinearMap.ext_on span_range_homOver ?_
    rintro _ ⟨η, rfl⟩
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
    exact (hg _).trans (hG m hm).symm

/-- The 2-morphisms of degree `n` over `k` are the combinations of the images of the integral
ones of that degree. -/
theorem degree_eq_span (gdeg : G → ℤ) (n : ℤ) :
    Hom₂.degree gdeg (relationsOver k act reg dom cod R) a x y n =
      Submodule.span k (homOver k act reg dom cod R a x y ''
        {η | η ∈ Hom₂.degree gdeg R a x y n}) := by
  refine le_antisymm (fun η hη => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨m, hm, hd, rfl⟩ := Hom₂.mem_degree_iff.1 hη
    let B := FreeAlgebra.basisFreeMonoid k (Layer L G)
    have e₁ : cells k act reg dom cod a x y =
        Submodule.span k (B '' {w | IsDiag act reg dom cod a x y w.toList}) :=
      congrArg (Submodule.span k) (Set.ext fun m =>
        ⟨fun ⟨d, hd, h⟩ => ⟨FreeMonoid.ofList d, hd, (basis_ofList d).trans h.symm⟩,
          fun ⟨w, hw, h⟩ => ⟨w.toList, hw, h.symm.trans (basis_ofList w.toList)⟩⟩)
    have e₂ : PreCell.homogeneousPart k gdeg n =
        Submodule.span k (B '' {w | layersDeg gdeg w.toList = n}) :=
      congrArg (Submodule.span k) (Set.ext fun m =>
        ⟨fun ⟨d, hd, h⟩ => ⟨FreeMonoid.ofList d, hd, (basis_ofList d).trans h.symm⟩,
          fun ⟨w, hw, h⟩ => ⟨w.toList, hw, h.symm.trans (basis_ofList w.toList)⟩⟩)
    have h : m ∈ Submodule.span k (B '' {w | IsDiag act reg dom cod a x y w.toList ∧
        layersDeg gdeg w.toList = n}) :=
      B.mem_span_image.2 fun w hw =>
        ⟨B.mem_span_image.1 (e₁ ▸ hm) hw, B.mem_span_image.1 (e₂ ▸ hd) hw⟩
    suffices ∃ hm' : m ∈ cells k act reg dom cod a x y, Hom₂.mk _ m hm' ∈ Submodule.span k
        (homOver k act reg dom cod R a x y '' {η | η ∈ Hom₂.degree gdeg R a x y n}) from this.2
    clear hη hd e₁ e₂ hm
    induction h using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨w, ⟨hw, hn⟩, rfl⟩ := hm
      refine ⟨(basis_ofList (k := k) w.toList).symm ▸ prod_mem_cells hw, Submodule.subset_span
        ⟨Hom₂.mk R _ (prod_mem_cells hw), Hom₂.mem_degree_iff.2 ⟨_, prod_mem_cells hw,
          hn ▸ prod_mem_homogeneousPart w.toList, rfl⟩, ?_⟩⟩
      exact (homOver_mk _).trans
        (Hom₂.mk_congr ((toRing_prod k _).trans (basis_ofList w.toList).symm))
    | zero => exact ⟨Submodule.zero_mem _, by rw [Hom₂.mk_zero]; exact Submodule.zero_mem _⟩
    | add m n _ _ hm hn =>
      obtain ⟨hm, hm'⟩ := hm
      obtain ⟨hn, hn'⟩ := hn
      exact ⟨add_mem hm hn, by rw [Hom₂.mk_add hm hn]; exact add_mem hm' hn'⟩
    | smul c m _ hm =>
      obtain ⟨hm, hm'⟩ := hm
      exact ⟨Submodule.smul_mem _ c hm, by rw [Hom₂.mk_smul c hm]; exact Submodule.smul_mem _ c hm'⟩
  · rintro _ ⟨η, hη, rfl⟩
    obtain ⟨m, hm, hd, rfl⟩ := Hom₂.mem_degree_iff.1 hη
    exact Hom₂.mem_degree_iff.2
      ⟨toRing k m, toRing_mem_cells hm, toRing_mem_homogeneousPart hd, rfl⟩

end FurtherTheory.PresentedBaseChange
