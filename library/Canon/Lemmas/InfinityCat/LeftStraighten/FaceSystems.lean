import Canon.Lemmas.InfinityCat.LeftStraighten.PartialSystem
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemSpan

/-!
# Systems on the faces

Simplices with systems on all faces of `S × Δ[n + 1]` that agree on common faces, cut out of
one family over a part `j : B ⟶ S × Δ[n + 1]` that contains all faces (the boundary or everything),
have common objects over the vertices and give transports along all proper chains; a system on
the whole extending these restricts to the given simplices on the faces.  No fibration condition
enters.

## Main results

* `InfinityCat.LeftStraighten.SystemSimplex.exists_agree`: the common objects and the systems on
  the faces.
* `InfinityCat.LeftStraighten.SystemSimplex.exists_partialSystem`: the case of the whole.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

namespace InfinityCat.LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

namespace out

/-- Preimages of chains under an injective monotone map that hits all their elements. -/
theorem exists_image_eq {m : ℕ} {f : Fin (m + 1) →o Fin (n + 1)} (hf : Function.Injective f)
    {a : Fin (m + 1)} {b : Fin (n + 1)} (hab : f a = b) {d : SimplexCategoryᵒᵖ}
    (I : (out.{u} b).obj d) (h : ∀ k ∈ mem I (Fin.last _), ∃ l, f l = k) :
    ∃ J : (out.{u} a).obj d, ∀ j, (mem J j).image f = mem I j := by
  refine ⟨mk (fun j => Finset.univ.filter fun l => f l ∈ mem I j)
    (fun _ _ hj l hl => Finset.mem_filter.2
      ⟨Finset.mem_univ _, subsetCube.chain_mono I.1 hj (Finset.mem_filter.1 hl).2⟩)
    (fun j => Finset.mem_filter.2 ⟨Finset.mem_univ _, hab ▸ self_mem I j⟩)
    (fun j l hl => not_lt.1 fun hlt => hf.ne hlt.ne
      (le_antisymm (f.monotone hlt.le)
        (hab ▸ le_of_mem I (Finset.mem_filter.1 hl).2))), fun j => Finset.ext fun k => ?_⟩
  change k ∈ (Finset.univ.filter fun l => f l ∈ mem I j).image f ↔ _
  rw [Finset.mem_image]
  refine ⟨?_, fun hk => ?_⟩
  · rintro ⟨l, hl, rfl⟩
    exact (Finset.mem_filter.1 hl).2
  · obtain ⟨l, rfl⟩ := h k (mem_subset_last I j hk)
    exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hk⟩, rfl⟩

/-- A chain avoiding a vertex comes from the opposite face. -/
theorem exists_face_eq {v : Fin (n + 2)} {a : Fin (n + 1)} {d : SimplexCategoryᵒᵖ}
    (I : (out.{u} ((SimplexCategory.δ v).toOrderHom a)).obj d) (hv : v ∉ mem I (Fin.last _)) :
    ∃ J : (out.{u} a).obj d, (image (SimplexCategory.δ v).toOrderHom a).app d J = I := by
  obtain ⟨J, hJ⟩ := exists_image_eq Fin.succAbove_right_injective rfl I fun k hk =>
    Fin.exists_succAbove_eq fun h => hv (h ▸ hk)
  exact ⟨J, out.ext hJ⟩

end out

/-- An element of a family of sets over equal indices moves naturally. -/
theorem heq_map {α : Type*} (X : α → Over S) {i i' : α} (h : i = i') {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') {x : (X i).left.obj d} {x' : (X i').left.obj d} (hx : HEq x x') :
    HEq ((X i).left.map θ x) ((X i').left.map θ x') := by
  subst h
  rw [eq_of_heq hx]

/-- Elements of a family of sets over equal indices have equal bases. -/
theorem hom_eq_of_heq {α : Type*} (X : α → Over S) {i i' : α} (h : i = i')
    {d : SimplexCategoryᵒᵖ} {x : (X i).left.obj d} {x' : (X i').left.obj d} (hx : HEq x x') :
    (X i).hom.app d x = (X i').hom.app d x' := by
  subst h
  rw [eq_of_heq hx]

namespace FaceSystems

variable {B : SSet.{u}} {j : B ⟶ S ⊗ Δ[n + 1]} [Mono j] {g : Fin (n + 2) → (S ⊗ Δ[n] ⟶ B)}
  {e : Family B} {X : Fin (n + 2) → Over S}
  (σ : ∀ v : Fin (n + 2), System (e.pull (g v)) fun a => X ((SimplexCategory.δ v).toOrderHom a))

/-- The agreement of the systems on the faces: their restrictions to a common face are the
same. -/
def Agree : Prop :=
  ∀ (m : SimplexCategory) (v w : Fin (n + 2)) (θ θ' : m ⟶ ⦋n⦌),
    θ ≫ SimplexCategory.δ v = θ' ≫ SimplexCategory.δ w →
      (⟨_, _, σ v⟩ : SystemSimplex S ⦋n⦌).restrict θ =
        (⟨_, _, σ w⟩ : SystemSimplex S ⦋n⦌).restrict θ'

/-- Equal simplices with systems cut out of a family have equal transports. -/
theorem map_eq_of_eq {m : SimplexCategory} {B : SSet.{u}} (e : Family B)
    {g g' : S ⊗ Δ[m.len] ⟶ B} (hg : g = g') {Y Y' : Fin (m.len + 1) → Over S}
    (τ : System (e.pull g) Y) (τ' : System (e.pull g') Y')
    (h : (⟨e.pull g, Y, τ⟩ : SystemSimplex S m) = ⟨e.pull g', Y', τ'⟩) {k : Fin (m.len + 1)}
    {d : SimplexCategoryᵒᵖ} {x : (Y k).left.obj d} {x' : (Y' k).left.obj d} (hx : HEq x x')
    (K : (out.{u} k).obj d) :
    (e.pullMap g).app d ((τ.map k).app d (x, K)) =
      (e.pullMap g').app d ((τ'.map k).app d (x', K)) := by
  subst hg
  obtain ⟨-, hY, hτ⟩ := SystemSimplex.mk.inj h
  subst hY
  obtain rfl := eq_of_heq hτ
  rw [eq_of_heq hx]

/-- The transport of a face, in the whole family. -/
def faceApp (v : Fin (n + 2)) (a : Fin (n + 1)) {d : SimplexCategoryᵒᵖ}
    (x : (X ((SimplexCategory.δ v).toOrderHom a)).left.obj d) (J : (out.{u} a).obj d) :
    e.total.obj d :=
  (e.pullMap (g v)).app d (((σ v).map a).app d (x, J))

/-- Faces that agree give equal transports along the images of a chain on a common face. -/
theorem Agree.faceApp_eq_of_common (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v))
    (hσ : Agree σ) {v w : Fin (n + 2)} {m : SimplexCategory}
    {θ θ' : m ⟶ ⦋n⦌} (hθ : θ ≫ SimplexCategory.δ v = θ' ≫ SimplexCategory.δ w)
    {a b : Fin (n + 1)} {k : Fin (m.len + 1)} (ha : θ.toOrderHom k = a) (hb : θ'.toOrderHom k = b)
    {d : SimplexCategoryᵒᵖ} {x : (X ((SimplexCategory.δ v).toOrderHom a)).left.obj d}
    {x' : (X ((SimplexCategory.δ w).toOrderHom b)).left.obj d} (hx : HEq x x')
    (K : (out.{u} k).obj d) (J : (out.{u} a).obj d) (J' : (out.{u} b).obj d)
    (hJ : ∀ j, (out.mem K j).image θ.toOrderHom = out.mem J j)
    (hJ' : ∀ j, (out.mem K j).image θ'.toOrderHom = out.mem J' j) :
    faceApp σ v a x J = faceApp σ w b x' J' := by
  subst ha hb
  obtain rfl : (out.image θ.toOrderHom k).app d K = J := out.ext hJ
  obtain rfl : (out.image θ'.toOrderHom k).app d K = J' := out.ext hJ'
  have hθg : S ◁ SSet.stdSimplex.map θ ≫ g v = S ◁ SSet.stdSimplex.map θ' ≫ g w := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hg, hg,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (S ◁ ·) ((SSet.stdSimplex.map_comp θ (SimplexCategory.δ v)).symm.trans
      ((congrArg SSet.stdSimplex.map hθ).trans
        (SSet.stdSimplex.map_comp θ' (SimplexCategory.δ w))))
  have h := map_eq_of_eq e hθg _ _ (hσ _ v w θ θ' hθ) (k := k) hx K
  change (e.pullMap (g v)).app d
      (((σ v).map (θ.toOrderHom k)).app d (x, (out.image θ.toOrderHom k).app d K)) =
    (e.pullMap (g w)).app d
      (((σ w).map (θ'.toOrderHom k)).app d (x', (out.image θ'.toOrderHom k).app d K))
  rw [← (σ v).restrictMap_pullMap θ k x K, ← (σ w).restrictMap_pullMap θ' k x' K]
  exact h

/-- Faces that agree give equal transports along chains with equal images. -/
theorem Agree.faceApp_eq
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) (hσ : Agree σ) {v w : Fin (n + 2)} {a b : Fin (n + 1)}
    (hab : (SimplexCategory.δ v).toOrderHom a = (SimplexCategory.δ w).toOrderHom b)
    {d : SimplexCategoryᵒᵖ} {x : (X ((SimplexCategory.δ v).toOrderHom a)).left.obj d}
    {x' : (X ((SimplexCategory.δ w).toOrderHom b)).left.obj d} (hx : HEq x x')
    (J : (out.{u} a).obj d) (J' : (out.{u} b).obj d)
    (hJ : ∀ j, (out.mem J j).image (SimplexCategory.δ v).toOrderHom =
      (out.mem J' j).image (SimplexCategory.δ w).toOrderHom) :
    faceApp σ v a x J = faceApp σ w b x' J' := by
  classical
  -- the smallest common face
  obtain ⟨m, hm⟩ : ∃ m, (out.mem J (Fin.last d.unop.len)).card = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 (out.nonempty J _))).symm⟩
  let f₁ : Fin (m + 1) ↪o Fin (n + 1) := (out.mem J _).orderEmbOfFin hm
  have hcard : (out.mem J' (Fin.last d.unop.len)).card = m + 1 := by
    rw [← hm, ← Finset.card_image_of_injective _ Fin.succAbove_right_injective,
      ← Finset.card_image_of_injective (out.mem J _) Fin.succAbove_right_injective]
    exact (congrArg Finset.card (hJ _)).symm
  let f₂ : Fin (m + 1) ↪o Fin (n + 1) := (out.mem J' _).orderEmbOfFin hcard
  let θ : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk f₁.toOrderHom
  let θ' : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk f₂.toOrderHom
  have hcomp : ∀ l, (SimplexCategory.δ v).toOrderHom (f₁ l) =
      (SimplexCategory.δ w).toOrderHom (f₂ l) := by
    have hs : ((out.mem J' (Fin.last d.unop.len)).image
        (SimplexCategory.δ w).toOrderHom).card = m + 1 :=
      (Finset.card_image_of_injective _ Fin.succAbove_right_injective).trans hcard
    intro l
    have h₁ := congrFun (Finset.orderEmbOfFin_unique hs
      (f := fun l => (SimplexCategory.δ v).toOrderHom (f₁ l))
      (fun l => hJ _ ▸ Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ hm l))
      ((Fin.strictMono_succAbove v).comp f₁.strictMono)) l
    have h₂ := congrFun (Finset.orderEmbOfFin_unique hs
      (f := fun l => (SimplexCategory.δ w).toOrderHom (f₂ l))
      (fun l => Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ hcard l))
      ((Fin.strictMono_succAbove w).comp f₂.strictMono)) l
    exact h₁.trans h₂.symm
  have hθ : θ ≫ SimplexCategory.δ v = θ' ≫ SimplexCategory.δ w :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hcomp))
  have hmem : ∀ l ∈ out.mem J (Fin.last d.unop.len), ∃ i, f₁ i = l := fun l hl => by
    have h : l ∈ Set.range f₁ := by
      rw [Finset.range_orderEmbOfFin]
      exact hl
    exact h
  obtain ⟨k, hk⟩ := hmem a (out.self_mem J _)
  obtain ⟨K, hK⟩ := out.exists_image_eq (f := θ.toOrderHom) f₁.injective hk J hmem
  refine hσ.faceApp_eq_of_common σ hg hθ (k := k) hk (Fin.succAbove_right_injective
    ((hcomp k).symm.trans ((congrArg _ hk).trans hab))) hx K J J' hK fun j => ?_
  refine Finset.image_injective (f := w.succAbove) Fin.succAbove_right_injective ?_
  change ((out.mem K j).image θ'.toOrderHom).image (SimplexCategory.δ w).toOrderHom = _
  refine Eq.trans ?_ (hJ j)
  rw [← hK j, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun l _ => (hcomp l).symm

/-- A value of the face transports on a chain: the transport of a face the chain comes from. -/
def IsFaceValue {i : Fin (n + 2)} {d : SimplexCategoryᵒᵖ} (x : (X i).left.obj d)
    (I : (out.{u} i).obj d) (z : e.total.obj d) : Prop :=
  ∃ (v : Fin (n + 2)) (a : Fin (n + 1)) (_ : (SimplexCategory.δ v).toOrderHom a = i)
    (x' : (X ((SimplexCategory.δ v).toOrderHom a)).left.obj d) (J : (out.{u} a).obj d),
      HEq x' x ∧ (∀ j, (out.mem J j).image (SimplexCategory.δ v).toOrderHom = out.mem I j) ∧
        z = faceApp σ v a x' J

variable {i : Fin (n + 2)} {d : SimplexCategoryᵒᵖ} {x : (X i).left.obj d}
  {I : (out.{u} i).obj d}

/-- The face value is unique. -/
theorem Agree.isFaceValue_unique
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) (hσ : Agree σ) {z z' : e.total.obj d}
    (hz : IsFaceValue σ x I z) (hz' : IsFaceValue σ x I z') : z = z' := by
  obtain ⟨v, a, ha, x₁, J, hx₁, hJ, rfl⟩ := hz
  obtain ⟨w, b, hb, x₂, J', hx₂, hJ', rfl⟩ := hz'
  exact hσ.faceApp_eq σ hg (ha.trans hb.symm) (hx₁.trans hx₂.symm) J J'
    fun j => (hJ j).trans (hJ' j).symm

/-- A chain that avoids a vertex has a representative on the opposite face. -/
theorem exists_representative (x : (X i).left.obj d) (I : (out.{u} i).obj d) {v : Fin (n + 2)}
    (hv : v ∉ out.mem I (Fin.last _)) :
    ∃ (a : Fin (n + 1)) (_ : (SimplexCategory.δ v).toOrderHom a = i)
      (x' : (X ((SimplexCategory.δ v).toOrderHom a)).left.obj d) (J : (out.{u} a).obj d),
      HEq x' x ∧ ∀ j, (out.mem J j).image (SimplexCategory.δ v).toOrderHom = out.mem I j := by
  obtain ⟨a, rfl⟩ : ∃ a, (SimplexCategory.δ v).toOrderHom a = i :=
    Fin.exists_succAbove_eq fun h => hv (h ▸ out.self_mem I _)
  obtain ⟨J, hJ⟩ := out.exists_face_eq I hv
  exact ⟨a, rfl, x, J, HEq.rfl, fun j => congrArg (fun K => out.mem K j) hJ⟩

/-- The face value exists on proper chains. -/
theorem exists_isFaceValue (x : (X i).left.obj d) (hI : I ∈ (out.proper i).obj d) :
    ∃ z, IsFaceValue σ x I z := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ out.mem I (Fin.last d.unop.len) := by
    by_contra h
    push Not at h
    exact hI (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨a, ha, x', J, hx', hJ⟩ := exists_representative x I hv
  exact ⟨_, v, a, ha, x', J, hx', hJ, rfl⟩

/-- The face value is natural. -/
theorem IsFaceValue.map {z : e.total.obj d} (hz : IsFaceValue σ x I z) {d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') :
    IsFaceValue σ ((X i).left.map θ x) ((out.{u} i).map θ I) (e.total.map θ z) := by
  obtain ⟨v, a, ha, x', J, hx', hJ, rfl⟩ := hz
  refine ⟨v, a, ha, (X _).left.map θ x', (out.{u} a).map θ J, heq_map X ha θ hx',
    fun j => hJ _, ?_⟩
  exact ((NatTrans.naturality_apply (e.pullMap _) θ _).symm.trans
    (congrArg _ ((σ v).app_map a θ x' J).symm))

omit [Mono j] in
/-- The face value lies over the simplex and the largest elements of the chain. -/
theorem IsFaceValue.proj (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v))
    {z : e.total.obj d} (hz : IsFaceValue σ x I z) :
    j.app d z.1 = ((X i).hom.app d x, (out.maxMap i).app d I) := by
  obtain ⟨v, a, ha, x', J, hx', hJ, rfl⟩ := hz
  refine ((congrArg (fun φ : S ⊗ Δ[n] ⟶ S ⊗ Δ[n + 1] => φ.app d
      (((σ v).map a).app d (x', J)).1) (hg v)).trans
    (congrArg ((S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)).app d)
      ((σ v).proj_app a x' J))).trans (Prod.ext (hom_eq_of_heq X ha hx') ?_)
  refine out.stdSimplex_ext fun j =>
    (out.maxHom_image (SimplexCategory.δ v).toOrderHom a J j).symm.trans ?_
  refine out.maxHom_eq _ (by rw [out.mem_image, hJ]; exact out.maxHom_mem I j)
    fun l hl => out.le_maxHom I ?_
  rwa [out.mem_image, hJ] at hl

/-- The transports along proper chains given by the faces. -/
noncomputable def faceMap
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) (hσ : Agree σ) (i : Fin (n + 2)) :
    (X i).left ⊗ (out.proper.{u} i : SSet.{u}) ⟶ e.total where
  app _ := ↾fun t => (exists_isFaceValue σ t.1 t.2.2).choose
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    refine hσ.isFaceValue_unique σ hg ?_
      (IsFaceValue.map σ (exists_isFaceValue σ t.1 t.2.2).choose_spec θ)
    exact Exists.choose_spec _

/-- The transports along proper chains take the face values. -/
theorem isFaceValue_faceMap
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) (hσ : Agree σ) (x : (X i).left.obj d)
    (hI : I ∈ (out.proper i).obj d) :
    IsFaceValue σ x I ((faceMap σ hg hσ i).app d (x, ⟨I, hI⟩)) :=
  (exists_isFaceValue σ x hI).choose_spec

/-- The transports along proper chains are those of the faces. -/
theorem faceMap_image
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) (hσ : Agree σ) (v : Fin (n + 2)) (a : Fin (n + 1))
    (x : (X ((SimplexCategory.δ v).toOrderHom a)).left.obj d) (J : (out.{u} a).obj d)
    (hI : (out.image (SimplexCategory.δ v).toOrderHom a).app d J ∈ (out.proper _).obj d) :
    (faceMap σ hg hσ _).app d
        (x, ⟨(out.image (SimplexCategory.δ v).toOrderHom a).app d J, hI⟩) =
      faceApp σ v a x J :=
  hσ.isFaceValue_unique σ hg (isFaceValue_faceMap σ hg hσ x hI)
    ⟨v, a, rfl, x, J, HEq.rfl, fun _ => rfl, rfl⟩

/-- The transports along constant chains identify the objects with the parts over the
vertices. -/
theorem existsUnique_faceMap
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) (hσ : Agree σ) (i : Fin (n + 2)) {d : SimplexCategoryᵒᵖ}
    (t : e.total.obj d) (ht : (j.app d t.1).2 = stdSimplex.const (n + 1) i d) :
    ∃! x, (faceMap σ hg hσ i).app d (x, ⟨out.single i d, out.single_mem_proper i d⟩) = t := by
  obtain ⟨v, hv⟩ := exists_ne i
  obtain ⟨a, rfl⟩ : ∃ a, (SimplexCategory.δ v).toOrderHom a = i :=
    Fin.exists_succAbove_eq hv.symm
  have hsingle : ∀ x, (faceMap σ hg hσ ((SimplexCategory.δ v).toOrderHom a)).app d
      (x, ⟨out.single _ d, out.single_mem_proper _ d⟩) = faceApp σ v a x (out.single a d) := by
    intro x
    refine hσ.isFaceValue_unique σ hg (isFaceValue_faceMap σ hg hσ x (out.single_mem_proper _ d))
      ⟨v, a, rfl, x, out.single a d, HEq.rfl, fun j => ?_, rfl⟩
    exact congrArg (fun K => out.mem K j) (out.image_single (SimplexCategory.δ v).toOrderHom a)
  let b : (S ⊗ Δ[n]).obj d := ((j.app d t.1).1, stdSimplex.const n a d)
  have hj : ∀ b', j.app d ((g v).app d b') =
      (S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)).app d b' := fun b' =>
    congrArg (fun φ : S ⊗ Δ[n] ⟶ S ⊗ Δ[n + 1] => φ.app d b') (hg v)
  have hb : t.1 = (g v).app d b := by
    refine (mono_iff_injective (j.app d)).1 inferInstance (Eq.trans ?_ (hj b).symm)
    exact Prod.ext rfl (ht.trans (out.stdSimplex_ext fun _ => rfl))
  let t' : (e.pull (g v)).total.obj d := ⟨b, e.transport hb t.2⟩
  have ht' : (e.pullMap (g v)).app d t' = t :=
    e.mk_transport hb t.2
  obtain ⟨x, hx, huniq⟩ := (σ v).existsUnique a t' rfl
  refine ⟨x, (hsingle x).trans ((congrArg _ hx).trans ht'), fun x' hx' => huniq x' ?_⟩
  have h := ((hsingle x').symm.trans hx').trans ht'.symm
  refine Family.pull_total_ext e _ ?_ h
  refine ((σ v).proj_app a x' _).trans (Prod.ext ?_ (out.maxMap_single a))
  refine (congrArg Prod.fst ((σ v).proj_app a x' (out.single a d))).symm.trans ?_
  have h₁ := (hj _).symm.trans ((congrArg (fun z : e.total.obj d => j.app d z.1) h).trans (hj b))
  exact (congrArg Prod.fst h₁ :)

/-- The transports along proper chains respect cutting at a vertex. -/
theorem faceMap_split
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) (hσ : Agree σ) {i c : Fin (n + 2)} (h : i ≤ c) {d : SimplexCategoryᵒᵖ}
    (x : (X i).left.obj d) (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d)
    (y : (X c).left.obj d) (hc : ∀ j, c ∈ out.mem I j)
    (ha : (out.above i c).app d I ∈ (out.proper c).obj d)
    (hy : (faceMap σ hg hσ c).app d (y, ⟨out.single c d, out.single_mem_proper c d⟩) =
      (faceMap σ hg hσ i).app d
        (x, ⟨(out.below i c h).app d I, out.below_mem_proper h hI hc⟩)) :
    (faceMap σ hg hσ c).app d (y, ⟨(out.above i c).app d I, ha⟩) =
      (faceMap σ hg hσ i).app d (x, ⟨I, hI⟩) := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ out.mem I (Fin.last d.unop.len) := by
    by_contra h'
    push Not at h'
    exact hI (Finset.eq_univ_iff_forall.2 h')
  obtain ⟨a, rfl⟩ : ∃ a, (SimplexCategory.δ v).toOrderHom a = i :=
    Fin.exists_succAbove_eq fun h' => hv (h' ▸ out.self_mem I _)
  obtain ⟨b, rfl⟩ : ∃ b, (SimplexCategory.δ v).toOrderHom b = c :=
    Fin.exists_succAbove_eq fun h' => hv (h' ▸ hc _)
  obtain ⟨J, rfl⟩ := out.exists_face_eq I hv
  have hab : a ≤ b := (Fin.strictMono_succAbove v).le_iff_le.1 h
  have hbJ : ∀ j, b ∈ out.mem J j := fun j => by
    obtain ⟨l, hl, hlb⟩ := Finset.mem_image.1 (hc j)
    exact Fin.succAbove_right_injective hlb ▸ hl
  have e₁ := faceMap_image σ hg hσ v b y (out.single b d)
    (by rw [out.image_single]; exact out.single_mem_proper _ d)
  have e₂ := faceMap_image σ hg hσ v a x ((out.below a b hab).app d J)
    (by rw [← out.below_image]; exact out.below_mem_proper _ hI hc)
  have e₃ := faceMap_image σ hg hσ v b y ((out.above a b).app d J)
    (by rw [← out.above_image]; exact ha)
  have e₄ := faceMap_image σ hg hσ v a x J hI
  simp only [out.image_single] at e₁
  simp only [← out.below_image] at e₂
  simp only [← out.above_image] at e₃
  have hj : ∀ b', j.app d ((g v).app d b') =
      (S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)).app d b' := fun b' =>
    congrArg (fun φ : S ⊗ Δ[n] ⟶ S ⊗ Δ[n + 1] => φ.app d b') (hg v)
  rw [e₃, e₄]
  refine congrArg _ ((σ v).split hab x J y hbJ (Family.pull_total_ext e _ ?_ ?_))
  · refine ((σ v).proj_app b y _).trans (Eq.trans ?_ ((σ v).proj_app a x _).symm)
    refine Prod.ext ?_ ((out.maxMap_single b).trans
      ((out.maxMap_eq_iff _ _).2 fun j => out.maxHom_below hab J j).symm)
    have hb₁ : (((σ v).map b).app d (y, out.single b d)).1.1 =
        (((σ v).map a).app d (x, (out.below a b hab).app d J)).1.1 :=
      (congrArg Prod.fst ((hj _).symm.trans ((congrArg (fun z : e.total.obj d => j.app d z.1)
        (e₁.symm.trans (hy.trans e₂))).trans (hj _))) :)
    exact (congrArg Prod.fst ((σ v).proj_app b y _)).symm.trans
      (hb₁.trans (congrArg Prod.fst ((σ v).proj_app a x _)))
  · exact e₁.symm.trans (hy.trans e₂)

/-- Systems on the faces that agree give transports along the proper chains. -/
noncomputable def toPartialSystem
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) (hσ : Agree σ) : PartialSystem j e X where
  map := faceMap σ hg hσ
  map_proj i := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
    exact IsFaceValue.proj σ hg (isFaceValue_faceMap σ hg hσ t.1 t.2.2)
  existsUnique i d t ht := existsUnique_faceMap σ hg hσ i t ht
  split h _ x I hI y hc ha hy := faceMap_split σ hg hσ h x I hI y hc ha hy

/-- A system on the whole that extends the transports of the faces restricts to them. -/
theorem restrict_eq {e₁ : Family (S ⊗ Δ[n + 1])}
    (σ : ∀ v : Fin (n + 2), System ((e₁.pull j).pull (g v))
      fun a => X ((SimplexCategory.δ v).toOrderHom a))
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) (hσ : Agree σ)
    (τ : System e₁ X)
    (hτ : ∀ (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ) (x : (X i).left.obj d)
      (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d),
      (τ.map i).app d (x, I) = (e₁.pullMap j).app d ((toPartialSystem σ hg hσ).app i x I hI))
    (v : Fin (n + 2)) :
    (⟨e₁, X, τ⟩ : SystemSimplex S ⦋n + 1⦌).restrict (SimplexCategory.δ v) = ⟨_, _, σ v⟩ := by
  refine SystemSimplex.ext_pull e₁ (g' := g v ≫ j) (hg v).symm
    (τ.restrict (SimplexCategory.δ v)) (σ v) fun a => ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_)
  have hmem : (out.image (SimplexCategory.δ v).toOrderHom a).app d t.2 ∈
      (out.proper _).obj d := out.mem_proper_of_notMem (v := v) fun h => by
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h
    exact Fin.succAbove_ne v l hl
  exact (τ.restrictMap_pullMap _ a t.1 t.2).trans
    ((hτ _ d t.1 _ hmem).trans
      (congrArg ((e₁.pullMap j).app d) (faceMap_image σ hg hσ v a t.1 t.2 hmem)))

end FaceSystems

namespace SystemSimplex

/-- A simplex with a system is determined by its family and objects up to its system. -/
theorem exists_system_eq {m : SimplexCategory} (q : SystemSimplex S m)
    {e : Family (S ⊗ Δ[m.len])} {X : Fin (m.len + 1) → Over S} (he : q.family = e)
    (hX : q.obj = X) : ∃ τ : System e X, q = ⟨e, X, τ⟩ := by
  obtain ⟨e', X', τ⟩ := q
  obtain rfl : e' = e := he
  obtain rfl : X' = X := hX
  exact ⟨τ, rfl⟩

/-- Simplices with systems on the faces, cut out of one family and agreeing on common faces, are
systems on the faces for common objects over the vertices, and these agree. -/
theorem exists_agree {B : SSet.{u}} (e : Family B)
    {g : Fin (n + 2) → (S ⊗ Δ[n] ⟶ B)} (q : Fin (n + 2) → SystemSimplex S ⦋n⦌)
    (he : ∀ v, (q v).family = e.pull (g v))
    (hq : ∀ (m : SimplexCategory) (v w : Fin (n + 2)) (θ θ' : m ⟶ ⦋n⦌),
      θ ≫ SimplexCategory.δ v = θ' ≫ SimplexCategory.δ w →
        (q v).restrict θ = (q w).restrict θ') :
    ∃ (X : Fin (n + 2) → Over S) (σ : ∀ v : Fin (n + 2), System (e.pull (g v))
        fun a => X ((SimplexCategory.δ v).toOrderHom a)),
      (∀ v, q v = ⟨_, _, σ v⟩) ∧ FaceSystems.Agree σ ∧
        ∀ v a, (q v).obj a = X ((SimplexCategory.δ v).toOrderHom a) := by
  have hrep : ∀ i : Fin (n + 2), ∃ (v : Fin (n + 2)) (a : Fin (n + 1)),
      (SimplexCategory.δ v).toOrderHom a = i := fun i =>
    let ⟨v, hv⟩ := exists_ne i
    ⟨v, Fin.exists_succAbove_eq hv.symm⟩
  choose V A hVA using hrep
  let X : Fin (n + 2) → Over S := fun i => (q (V i)).obj (A i)
  have hX : ∀ v a, (q v).obj a = X ((SimplexCategory.δ v).toOrderHom a) := fun v a => by
    have hcomm : SimplexCategory.const ⦋0⦌ ⦋n⦌ a ≫ SimplexCategory.δ v =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ (A ((SimplexCategory.δ v).toOrderHom a)) ≫
          SimplexCategory.δ (V ((SimplexCategory.δ v).toOrderHom a)) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => (hVA _).symm))
    exact congrArg (fun r : SystemSimplex S ⦋0⦌ => r.obj 0) (hq _ v _ _ _ hcomm)
  choose σ hσ using fun v => exists_system_eq (q v) (he v) (funext (hX v))
  refine ⟨X, σ, hσ, fun m v w θ θ' h => ?_, hX⟩
  rw [← hσ v, ← hσ w]
  exact hq m v w θ θ' h

/-- Simplices with systems on the faces, cut out of one family and agreeing on common faces, have
common objects over the vertices and give transports along the proper chains, and a system that
extends these restricts to them. -/
theorem exists_partialSystem (e : Family (S ⊗ Δ[n + 1]))
    (q : Fin (n + 2) → SystemSimplex S ⦋n⦌)
    (he : ∀ v, (q v).family = e.pull (S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)))
    (hq : ∀ (m : SimplexCategory) (v w : Fin (n + 2)) (θ θ' : m ⟶ ⦋n⦌),
      θ ≫ SimplexCategory.δ v = θ' ≫ SimplexCategory.δ w →
        (q v).restrict θ = (q w).restrict θ') :
    ∃ (X : Fin (n + 2) → Over S) (p : PartialSystem (𝟙 (S ⊗ Δ[n + 1])) e X),
      (∀ v a, (q v).obj a = X ((SimplexCategory.δ v).toOrderHom a)) ∧
        ∀ τ : System e X,
          (∀ (i : Fin (n + 2)) (d : SimplexCategoryᵒᵖ) (x : (X i).left.obj d)
            (I : (out.{u} i).obj d) (hI : I ∈ (out.proper i).obj d),
            (τ.map i).app d (x, I) = p.app i x I hI) →
          ∀ v, (⟨e, X, τ⟩ : SystemSimplex S ⦋n + 1⦌).restrict (SimplexCategory.δ v) = q v := by
  obtain ⟨X, σ, hqσ, hσ, hX⟩ := exists_agree e q he hq
  refine ⟨X, FaceSystems.toPartialSystem (j := 𝟙 _) σ (fun v => Category.comp_id _) hσ, hX,
    fun τ hτ v => ?_⟩
  rw [hqσ v]
  exact FaceSystems.restrict_eq (j := 𝟙 _) σ (fun v => Category.comp_id _) hσ τ hτ v

end SystemSimplex

end InfinityCat.LeftStraighten
