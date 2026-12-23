import Canon.Lemmas.Bordism.Higher.BoundaryFamilies
import Canon.Lemmas.HigherFusion.Ribbon.Framings.FrameMaps
import Canon.Lemmas.HigherFusion.Ribbon.Framings.WallData

/-!
# Wall data over the boundary of a simplex

Wall data of a family of framings pull back along maps of the parameters.  Wall data of a family
over the boundary of a simplex, given as compatible ones of its images under the retractions onto
the proper faces, extend to the simplex.

## Main results

* `HigherFusion.WalledBundle.IsWallData.pull`
* `HigherFusion.WalledBundle.exists_isWallData_of_faceRetraction`
-/

open CategoryTheory Set Filter Topology HigherBord
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube simplex IsSmooth)
open Region (face lower simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)

/-- A map that is continuous on the parts of a set over finitely many closed sets is continuous on
the part over their union. -/
theorem continuousOn_iUnion_of_isClosed {X Y Z ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [Finite ι] {S : Set X} {A : ι → Set Z} (hA : ∀ i, IsClosed (A i))
    {p : X → Z} (hp : Continuous p) {f : X → Y} (h : ∀ i, ContinuousOn f {x ∈ S | p x ∈ A i}) :
    ContinuousOn f {x ∈ S | p x ∈ ⋃ i, A i} := by
  have e : {x ∈ S | p x ∈ ⋃ i, A i} = ⋃ i, {x ∈ S | p x ∈ A i} := by
    ext
    simp
  intro x hx
  rw [e, ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
  intro i
  by_cases hi : p x ∈ A i
  · exact h i x ⟨hx.1, hi⟩
  · exact continuousWithinAt_of_notMem_closure fun h' =>
      hi (closure_minimal (fun _ hy => hy.2) ((hA i).preimage hp) h')

namespace WalledBundle

variable {P Q : ParameterSpace} {l n q : ℕ}

section

variable {B : WalledBundle Q n} {φ : B.frames.Framing 3} {E : ∀ j : Fin (n + 1),
    (Q.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ}
  {S : ∀ j : Fin (n + 1), (Q.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ}
  {h : ∀ j : Fin (n + 1), (Q.prod (cube j)).Points (B.unzip j).dim → ℝ}
  {Y : Type*} [TopologicalSpace Y]

/-- Functions on the total space pull back along smooth maps of the parameters. -/
theorem IsTotalMap.pull {f : ∀ j : Fin (n + 1), (Q.prod (cube j)).Points (B.unzip j).dim → Y}
    (H : IsTotalMap univ f) {g : P.Point → Q.Point} (hg : IsSmooth g) :
    IsTotalMap (B := B.pull g hg) univ fun j w => f j (w.1, g w.2.1, w.2.2) where
  continuousOn j := by
    have := hg.continuous
    exact (H.continuousOn j).comp (by fun_prop) fun x hx => hx
  link i j hij w hw _ hi := H.link i j hij (w.1, g w.2.1, w.2.2) hw trivial hi

/-- Wall data pull back along smooth maps of the parameters. -/
theorem IsWallData.pull (H : IsWallData φ univ E S h) {g : P.Point → Q.Point} (hg : IsSmooth g) :
    IsWallData (φ.comap (B.pullFrames hg)) univ
      (fun j x => E j ((x.1.1, g x.1.2.1, x.1.2.2), x.2))
      (fun j w => S j (w.1, g w.2.1, w.2.2)) (fun j w => h j (w.1, g w.2.1, w.2.2)) where
  isWallExtensionAt j := by
    have H := H.isWallExtensionAt j
    refine ⟨?_, fun w _ => H.exists_matrix (w.1, g w.2.1, w.2.2) trivial, ?_, ?_⟩
    · have := hg.continuous
      exact H.continuousOn.comp (by fun_prop) fun x hx => hx
    · intro i hij x hx _ hi L hL
      exact H.link i hij ((x.1.1, g x.1.2.1, x.1.2.2), x.2) hx trivial hi L hL
    · intro m x hx hw _ u
      exact H.wall m ⟨((x.1.1.1, g x.1.1.2.1, x.1.1.2.2), x.1.2), x.2⟩ hx hw trivial u
  isTotalMap_proj := H.isTotalMap_proj.pull hg
  isTotalMap_dist := H.isTotalMap_dist.pull hg
  isProjectionMatrix j w hw _ := H.isProjectionMatrix j (w.1, g w.2.1, w.2.2) hw trivial
  nonneg j w hw _ := H.nonneg j (w.1, g w.2.1, w.2.2) hw trivial
  eq_zero_iff j w hw ho _ := H.eq_zero_iff j (w.1, g w.2.1, w.2.2) hw ho trivial

end

section

variable {B : WalledBundle P n} {φ : B.frames.Framing 3} {E : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ}
  {S : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ}
  {h : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → ℝ}
  {Y : Type*} [TopologicalSpace Y]
  {f f' : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Y}

/-- Functions over finitely many closed sets of parameters are functions over their union. -/
theorem IsTotalMap.iUnion {ι : Type*} [Finite ι] {A : ι → Set P.Point} (hA : ∀ i, IsClosed (A i))
    (H : ∀ i, IsTotalMap (B := B) (A i) f) : IsTotalMap (B := B) (⋃ i, A i) f where
  continuousOn j := continuousOn_iUnion_of_isClosed hA (by fun_prop) fun i => (H i).continuousOn j
  link i j hij w hw hy hi := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    exact (H k).link i j hij w hw hk hi

/-- Wall data over finitely many closed sets of parameters are wall data over their union. -/
theorem IsWallData.iUnion {ι : Type*} [Finite ι] {A : ι → Set P.Point} (hA : ∀ i, IsClosed (A i))
    (H : ∀ i, IsWallData φ (A i) E S h) : IsWallData φ (⋃ i, A i) E S h where
  isWallExtensionAt j := by
    refine ⟨continuousOn_iUnion_of_isClosed hA (by fun_prop) fun i =>
      ((H i).isWallExtensionAt j).continuousOn, fun w hy => ?_, fun i hij x hx hy => ?_,
        fun m x hx hw hy => ?_⟩ <;>
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    · exact ((H k).isWallExtensionAt j).exists_matrix w hk
    · exact ((H k).isWallExtensionAt j).link i hij x hx hk
    · exact ((H k).isWallExtensionAt j).wall m x hx hw hk
  isTotalMap_proj := .iUnion hA fun i => (H i).isTotalMap_proj
  isTotalMap_dist := .iUnion hA fun i => (H i).isTotalMap_dist
  isProjectionMatrix j w hw hy := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    exact (H k).isProjectionMatrix j w hw hk
  nonneg j w hw hy := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    exact (H k).nonneg j w hw hk
  eq_zero_iff j w hw ho hy := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    exact (H k).eq_zero_iff j w hw ho hk

variable {g : P.Point → P.Point} {hg : IsSmooth g}

/-- A map does not move the points over the parameters that it fixes. -/
theorem point_pull {j : Fin (n + 1)} {w : (P.prod (cube j)).Points (B.unzip j).dim}
    (hw : g w.2.1 = w.2.1) :
    ((w.1, g w.2.1, w.2.2) : (P.prod (cube j)).Points (B.unzip j).dim) = w :=
  congrArg (fun y => (w.1, y, w.2.2)) hw

/-- The points over the parameters that a map fixes lie in the family pulled back along the map. -/
theorem mem_pull_space {j : Fin (n + 1)} {w : (P.prod (cube j)).Points (B.unzip j).dim}
    (hw : w ∈ (B.unzip j).space) (hy : w.2.1 ∈ {y | g y = y}) :
    w ∈ ((B.pull g hg).unzip j).space :=
  (congrArg (· ∈ (B.unzip j).space) (point_pull hy)).mpr hw

/-- Functions on the total space of the family pulled back along a map of the parameters are
functions on that of the family over the parameters that the map fixes. -/
theorem IsTotalMap.of_pull (H : IsTotalMap (B := B.pull g hg) univ f')
    (e : ∀ j w, g w.2.1 = w.2.1 → f j w = f' j w) : IsTotalMap (B := B) {y | g y = y} f where
  continuousOn j := ((H.continuousOn j).mono
    fun w (hw : _ ∧ _) => ⟨mem_pull_space hw.1 hw.2, trivial⟩).congr fun w hw => e j w hw.2
  link i j hij w hw hy hi := by
    rw [e j w hy, ← H.link i j hij w (mem_pull_space hw hy) trivial hi]
    exact (e i (_, w.2.1, _) hy).trans
      (congrArg (f' i) (Prod.ext (congrArg (B.link i j hij) (point_pull hy).symm) rfl))

/-- Wall data of the family pulled back along a map of the parameters are wall data of the family
over the parameters that the map fixes. -/
theorem IsWallData.of_pull {E' : ∀ j : Fin (n + 1),
      (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ}
    {S' : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ}
    {h' : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → ℝ}
    (H : IsWallData (φ.comap (B.pullFrames hg)) univ E' S' h')
    (hE : ∀ j x, g x.1.2.1 = x.1.2.1 → E j x = E' j x)
    (hS : ∀ j w, g w.2.1 = w.2.1 → S j w = S' j w)
    (hh : ∀ j w, g w.2.1 = w.2.1 → h j w = h' j w) : IsWallData φ {y | g y = y} E S h where
  isWallExtensionAt j := by
    have H := H.isWallExtensionAt j
    have hm {x : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ)}
        (hx : x ∈ (B.unzip j).tangents) (hy : x.1.2.1 ∈ {y | g y = y}) :
        x ∈ ((B.pull g hg).unzip j).tangents :=
      (congrArg (fun w => (w, x.2) ∈ (B.unzip j).tangents) (point_pull hy)).mpr hx
    refine ⟨(H.continuousOn.mono fun x (hx : _ ∧ _) => ⟨hm hx.1 hx.2, trivial⟩).congr
      fun x hx => hE j x hx.2, fun w hy => (H.exists_matrix w trivial).imp fun M hM v hv =>
        (hE j (w, v) hy).trans (hM v (hm hv hy)), fun i hij x hx hy hi L hL => ?_,
          fun m x hx hw hy u => ?_⟩
    · have hb : ((g x.1.2.1, x.1.2.2) : (P.prod (cube j)).Point) = x.1.2 := Prod.ext hy rfl
      refine (hE j x hy).trans ((H.link i hij x (hm hx hy) trivial hi L ?_).trans ?_)
      · exact (congrArg (fun b => HasFDerivWithinAt (fun y => B.link i j hij (y, b)) L
          {y | (y, b) ∈ (B.unzip j).space} x.1.1) hb).mpr hL
      · refine Eq.trans (congrArg (E' i) ?_)
          (hE i ((B.link i j hij x.1, x.1.2.1, lower hij x.1.2.2), L x.2) hy).symm
        exact Prod.ext (Prod.ext (congrArg (B.link i j hij) (point_pull hy)) rfl) rfl
    · let x' : ((B.pull g hg).unzip j).TangentFrame m :=
        ⟨x.1, (congrArg (fun w => w ∈ (B.unzip j).space ∧ Function.Injective x.1.2 ∧
          ∀ v, x.1.2 v ∈ (B.unzip j).tangent w) (point_pull hy)).mpr x.2⟩
      have h := H.wall m x' hx ((congrArg (· ∈ (B.unzip j).wall) (point_pull hy)).mpr hw) trivial u
      refine (Eq.trans ?_ h).trans (congrArg (WithLp.toLp 2) (hE j (x.1.1, x.1.2 u) hy).symm)
      exact congrArg (fun y => (φ.map m y).1 u) (TangentFrame.ext rfl (heq_of_eq
        (Subtype.ext (Prod.ext (point_pull hy).symm rfl))))
  isTotalMap_proj := H.isTotalMap_proj.of_pull hS
  isTotalMap_dist := H.isTotalMap_dist.of_pull hh
  isProjectionMatrix j w hw hy := by
    have h := H.isProjectionMatrix j w
      ((congrArg (· ∈ (B.unzip j).wall) (point_pull hy)).mpr hw) trivial
    rw [← hS j w hy, ← funext fun v => hE j (w, v) hy] at h
    exact (congrArg (fun w' => IsProjectionMatrix ((fun v => E j (w, v)) '' (B.unzip j).tangent w')
      (S j w)) (point_pull hy)).mp h
  nonneg j w hw hy := (H.nonneg j w (mem_pull_space hw hy) trivial).trans_eq (hh j w hy).symm
  eq_zero_iff j w hw ho hy := by
    have h := H.eq_zero_iff j w (mem_pull_space hw hy) ho trivial
    rw [← hh j w hy] at h
    exact h.trans (iff_of_eq (congrArg (· ∈ (B.unzip j).wall) (point_pull hy)))

end

/-- **Extension from the boundary.**  Compatible wall data of the images of a family of bundles over
a simplex under the retractions onto proper faces come from wall data of the family. -/
theorem exists_isWallData_of_faceRetraction {B : WalledBundle (simplex l) n}
    {φ : B.frames.Framing 3}
    {E : FaceRetraction l → ∀ j : Fin (n + 1), ((simplex l).prod (cube j)).Points (B.unzip j).dim ×
      (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ}
    {S : FaceRetraction l → ∀ j : Fin (n + 1), ((simplex l).prod (cube j)).Points (B.unzip j).dim →
      Matrix (Fin 3) (Fin 3) ℝ}
    {h : FaceRetraction l → ∀ j : Fin (n + 1),
      ((simplex l).prod (cube j)).Points (B.unzip j).dim → ℝ}
    (H : ∀ α, IsWallData (φ.comap (B.pullFrames (isSmooth_simplexMap α.1.toOrderHom))) univ
      (E α) (S α) (h α))
    (hE : ∀ α j, ((B.pull _ (isSmooth_simplexMap α.1.toOrderHom)).unzip j).IsTangentMap (E α j))
    (hSh : ∀ α (j : Fin (n + 1)) (w : ((simplex l).prod (cube j)).Points (B.unzip j).dim),
      w ∉ ((B.pull _ (isSmooth_simplexMap α.1.toOrderHom)).unzip j).space →
        S α j w = 0 ∧ h α j w = 0)
    (hα : ∀ α γ : FaceRetraction l, γ.1 ≫ α.1 = γ.1 →
      (fun j x => E α j ((x.1.1, simplexMap γ.1.toOrderHom x.1.2.1, x.1.2.2), x.2)) = E γ ∧
      (fun j w => S α j (w.1, simplexMap γ.1.toOrderHom w.2.1, w.2.2)) = S γ ∧
        (fun j w => h α j (w.1, simplexMap γ.1.toOrderHom w.2.1, w.2.2)) = h γ) :
    ∃ E' S' h', IsWallData φ univ E' S' h' ∧ (∀ j, (B.unzip j).IsTangentMap (E' j)) ∧
      (∀ j, ∀ w ∉ (B.unzip j).space, S' j w = 0 ∧ h' j w = 0) ∧ ∀ α : FaceRetraction l,
        (fun j x => E' j ((x.1.1, simplexMap α.1.toOrderHom x.1.2.1, x.1.2.2), x.2)) = E α ∧
        (fun j w => S' j (w.1, simplexMap α.1.toOrderHom w.2.1, w.2.2)) = S α ∧
          (fun j w => h' j (w.1, simplexMap α.1.toOrderHom w.2.1, w.2.2)) = h α := by
  obtain ⟨U, hU⟩ := FaceRetraction.exists_glue
    (V := (∀ j : Fin (n + 1), ((Fin (B.unzip j).dim → ℝ) × (cube j).Point) ×
        (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ) ×
      (∀ j : Fin (n + 1), (Fin (B.unzip j).dim → ℝ) × (cube j).Point → Matrix (Fin 3) (Fin 3) ℝ) ×
        (∀ j : Fin (n + 1), (Fin (B.unzip j).dim → ℝ) × (cube j).Point → ℝ))
    (u := fun α y => (fun j x => E α j ((x.1.1, y, x.1.2), x.2),
      fun j w => S α j (w.1, y, w.2), fun j w => h α j (w.1, y, w.2)))
    fun α γ e y => by
      obtain ⟨h₁, h₂, h₃⟩ := hα α γ e
      exact Prod.ext (funext fun j => funext fun x =>
          congrFun (congrFun h₁ j) ((x.1.1, y, x.1.2), x.2))
        (Prod.ext (funext fun j => funext fun w => congrFun (congrFun h₂ j) (w.1, y, w.2))
          (funext fun j => funext fun w => congrFun (congrFun h₃ j) (w.1, y, w.2)))
  have hA : ∀ α : FaceRetraction l, IsClosed {y | simplexMap α.1.toOrderHom y = y} := fun α =>
    isClosed_eq (isSmooth_simplexMap _).continuous continuous_id
  obtain ⟨E', S', h', H', hE', hSh', hEE, hSS⟩ := exists_isWallData (φ := φ)
    (isClosed_iUnion_of_finite hA) (.iUnion hA fun α => (H α).of_pull
      (E := fun j x => (U x.1.2.1).1 j ((x.1.1, x.1.2.2), x.2))
      (S := fun j w => (U w.2.1).2.1 j (w.1, w.2.2)) (h := fun j w => (U w.2.1).2.2 j (w.1, w.2.2))
      (fun j x e => congrFun (congrFun (congrArg Prod.fst (hU α x.1.2.1 e)) j) (_, _))
      (fun j w e => congrFun (congrFun (congrArg (fun u => u.2.1) (hU α w.2.1 e)) j) (_, _))
      fun j w e => congrFun (congrFun (congrArg (fun u => u.2.2) (hU α w.2.1 e)) j) (_, _))
  refine ⟨E', S', h', H', hE', hSh', fun α => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hα α α α.2.1
  have hα (y : ExtSimplex l) :
      simplexMap α.1.toOrderHom (simplexMap α.1.toOrderHom y) = simplexMap α.1.toOrderHom y := by
    have e : α.1.toOrderHom.comp α.1.toOrderHom = α.1.toOrderHom :=
      congrArg SimplexCategory.Hom.toOrderHom α.2.1
    exact (congrFun (simplexMap_comp _ _) y).symm.trans (congrArg (simplexMap · y) e)
  have hm (y : ExtSimplex l) : simplexMap α.1.toOrderHom y ∈
      ⋃ α : FaceRetraction l, {y | simplexMap α.1.toOrderHom y = y} := mem_iUnion.2 ⟨α, hα y⟩
  refine ⟨funext fun j => funext fun x => ?_, funext fun j => funext fun w => ?_,
    funext fun j => funext fun w => ?_⟩
  · by_cases hx : x ∈ ((B.pull _ (isSmooth_simplexMap α.1.toOrderHom)).unzip j).tangents
    · exact (hEE j _ hx (hm _)).trans ((congrFun (congrFun (congrArg Prod.fst (hU α _ (hα _))) j)
        (_, _)).trans (congrFun (congrFun h₁ j) x))
    · exact ((hE' j).eq_zero _ hx).trans ((hE α j).eq_zero x hx).symm
  · by_cases hw : w ∈ ((B.pull _ (isSmooth_simplexMap α.1.toOrderHom)).unzip j).space
    · exact (hSS j _ hw (hm _)).1.trans ((congrFun (congrFun (congrArg (fun u => u.2.1)
        (hU α _ (hα _))) j) (_, _)).trans (congrFun (congrFun h₂ j) w))
    · exact (hSh' j _ hw).1.trans (hSh α j w hw).1.symm
  · by_cases hw : w ∈ ((B.pull _ (isSmooth_simplexMap α.1.toOrderHom)).unzip j).space
    · exact (hSS j _ hw (hm _)).2.trans ((congrFun (congrFun (congrArg (fun u => u.2.2)
        (hU α _ (hα _))) j) (_, _)).trans (congrFun (congrFun h₃ j) w))
    · exact (hSh' j _ hw).2.trans (hSh α j w hw).2.symm

end WalledBundle

end HigherFusion
