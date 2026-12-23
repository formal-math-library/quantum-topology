import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.BlockRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.InnerVertices
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Points
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedRun

/-!
# The run of the involution in every face of a triangulation

A run at vertices inside a triangle, made in every face of a triangulation without self-folded
faces, is a run of the triangulation.  If in one triangle the relabelling of the involution takes
its matrix back to itself up to the half arrows along the sides, then so it does on the surface,
and the coordinates on the surface follow the values in the faces.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.Involution.surfaceRun`: the run in every face.
* `GarsideBaxter.DonaldsonThomas.Involution.innerReflect`: the relabelling of inner vertices.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.isSeedRun_surfaceRun`: the whole seed returns.
* `GarsideBaxter.DonaldsonThomas.Involution.isRegularRun_face`: regularity in each face.
* `GarsideBaxter.DonaldsonThomas.Involution.faceValues_surfaceRun`,
  `GarsideBaxter.DonaldsonThomas.Involution.sideValues_surfaceRun`: the coordinates.
-/

open Cluster Finset Function Matrix Surface FockGoncharov

noncomputable section

namespace GarsideBaxter.DonaldsonThomas.Involution

variable {S F E : Type*} [TopologicalSpace S] {m : ℕ} {T : Surface.IdealTriangulation S F E}

/-- The reflection keeps the two ends of a side in their roles. -/
theorem reflectVertex_sideVertex {a b : ℕ} (h : a + b = m ∧ a < m ∧ b < m)
    (h' : b + a = m ∧ b < m ∧ a < m) (k : Fin 3) :
    reflectVertex (sideVertex h k) = sideVertex h' k := by
  obtain ⟨h1, h2, h3⟩ := faceWeight_sideVertex h k
  obtain ⟨g1, g2, -⟩ := faceWeight_reflectVertex (p := sideVertex h k) h3
  obtain ⟨e1, -, e3⟩ := faceWeight_sideVertex h' k
  exact eq_of_mem_side g1 e3 (g2.trans (h2.trans e1.symm))

/-- The reflection keeps gluing. -/
theorem vertexGlued_reflect {a b : F × TriangleVertex m} (h : VertexGlued T.side m a b) :
    VertexGlued T.side m (a.1, reflectVertex a.2) (b.1, reflectVertex b.2) := by
  obtain ⟨k, l, hne, hs, ha, hb, h1, h2⟩ := h
  obtain ⟨a0, a1, a2⟩ := faceWeight_reflectVertex ha
  obtain ⟨b0, b1, b2⟩ := faceWeight_reflectVertex hb
  exact ⟨k, l, hne, hs, a0, b0, by dsimp only; omega, by dsimp only; omega⟩

variable (T) in
/-- The reflection on the vertices of the faces of the surface. -/
def vertexReflect : Quot (VertexGlued T.side m) ≃ Quot (VertexGlued T.side m) :=
  Quot.congr (Equiv.prodCongr (Equiv.refl F) reflectVertex) fun _ _ =>
    ⟨vertexGlued_reflect, fun h => by
      simpa [reflectVertex_reflectVertex] using vertexGlued_reflect h⟩

/-- The reflection of the class of a vertex of a face. -/
@[simp] theorem vertexReflect_mk (f : F) (p : TriangleVertex m) :
    vertexReflect T (Quot.mk _ (f, p)) = Quot.mk _ (f, reflectVertex p) := rfl

variable (T) in
/-- **The relabelling of the inner vertices by the involution.** -/
def innerReflect : InnerVertex T.side m ≃ InnerVertex T.side m :=
  (vertexReflect T).subtypeEquiv fun v => by
    constructor
    · rintro h ⟨f, p⟩ ha k hk
      have ha' := congrArg (vertexReflect T) ha
      obtain ⟨⟨g, r⟩, rfl⟩ := Quot.exists_rep v
      simp only [vertexReflect_mk, reflectVertex_reflectVertex] at ha'
      exact h _ ha' k (faceWeight_reflectVertex hk).1
    · rintro h ⟨f, p⟩ ha k hk
      exact h (f, reflectVertex p) (by rw [← ha, vertexReflect_mk]) k
        (faceWeight_reflectVertex hk).1

variable (T) in
/-- A vertex of a face as a vertex of the surface, by blocks. -/
def faceVertex (q : TriangleVertex m × F) : Quot (VertexGlued T.side m) :=
  Quot.mk _ (q.2, q.1)

/-- A vertex inside a face is alone. -/
theorem eq_of_faceVertex_eq {u i : TriangleVertex m × F} (hu : ∀ j, faceWeight u.1 j ≠ 0)
    (h : faceVertex T i = faceVertex T u) : i = u := by
  rcases (mk_eq_mk_iff T).1 h with e | ⟨k, l, -, -, -, hl, -⟩
  · exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  · exact absurd hl (hu _)

/-- Without self-folded faces a face has no two vertices at one point. -/
theorem injective_faceVertex (hT : ∀ f, Injective (T.side f)) (f : F) :
    Injective fun p : TriangleVertex m => faceVertex T (p, f) := by
  intro p r h
  rcases (mk_eq_mk_iff T).1 h with e | ⟨k, l, hne, hs, -⟩
  · exact congrArg Prod.snd e
  · exact absurd (congrArg (Prod.mk f) (hT f hs)) hne

variable (T) in
/-- A vertex inside a face as an inner vertex. -/
def interiorVertex (q : TriangleVertex m × F) (hq : ∀ j, faceWeight q.1 j ≠ 0) :
    InnerVertex T.side m :=
  ⟨faceVertex T q, fun a ha k hk => by
    have := eq_of_faceVertex_eq (i := (a.2, a.1)) hq ha
    exact absurd hk (by rw [← this] at hq; exact hq _)⟩

/-- An inner vertex is a vertex. -/
theorem injective_val : Injective fun u : InnerVertex T.side m => u.1 :=
  fun _ _ h => Subtype.ext h

variable [Fintype F]

variable (T) in
/-- **The run `ks` in every face.** -/
def surfaceRun (ks : List (TriangleVertex m)) (hks : ∀ p ∈ ks, ∀ j, faceWeight p j ≠ 0) :
    List (InnerVertex T.side m) :=
  (blockList ks (univ : Finset F).toList).pmap (interiorVertex T) fun q hq => by
    obtain ⟨f, -, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hks p hp

variable {ks : List (TriangleVertex m)} {hks : ∀ p ∈ ks, ∀ j, faceWeight p j ≠ 0}

/-- The run in the names of all vertices. -/
theorem map_val_surfaceRun :
    (surfaceRun T ks hks).map (fun u : InnerVertex T.side m => u.1) =
      (blockList ks (univ : Finset F).toList).map (faceVertex T) := by
  rw [surfaceRun, List.map_pmap]
  exact List.pmap_eq_map ..

/-- The vertices of the run are inside faces. -/
theorem forall_blockList (hks : ∀ p ∈ ks, ∀ j, faceWeight p j ≠ 0) :
    ∀ q ∈ blockList ks (univ : Finset F).toList, q ∈
      {u : TriangleVertex m × F | ∀ j, faceWeight u.1 j ≠ 0} := fun q hq => by
  obtain ⟨f, -, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  exact hks p hp

open Classical in
/-- The amalgamation of blocks, face by face. -/
theorem amalgamate_blockDiagonal (N : F → Matrix (TriangleVertex m) (TriangleVertex m) ℤ)
    (a b : Quot (VertexGlued T.side m)) :
    amalgamate (faceVertex T) (blockDiagonal N) a b = ∑ f, ∑ p, ∑ r,
      if Quot.mk _ (f, p) = a ∧ Quot.mk _ (f, r) = b then N f p r else 0 := by
  simp only [amalgamate, Matrix.of_apply, blockDiagonal_apply, Finset.sum_filter]
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun f _ => sum_congr rfl fun p _ => ?_
  by_cases hp : Quot.mk _ (f, p) = a
  · rw [if_pos (show faceVertex T (p, f) = a from hp), Fintype.sum_prod_type_right,
      sum_eq_single f (fun g _ hg => sum_eq_zero fun r _ => by simp [Ne.symm hg]) (by simp)]
    refine sum_congr rfl fun r _ => ?_
    simp [hp, faceVertex]
  · rw [if_neg (show ¬faceVertex T (p, f) = a from hp)]
    simp [hp]

open Classical in
/-- The matrix of all vertices is an amalgam of the faces. -/
theorem isAmalgam_faces :
    IsAmalgam (faceVertex T) {u : TriangleVertex m × F | ∀ j, faceWeight u.1 j ≠ 0} 0
      (blockDiagonal fun _ : F => innerArrows m) (vertexExchange T.side m) where
  alone u hu _ h := eq_of_faceVertex_eq hu h
  rest _ _ _ := ⟨rfl, rfl⟩
  eq_add a b := by
    rw [amalgamate_blockDiagonal, Matrix.zero_apply, zero_add, vertexExchange_apply]

open Classical in
/-- **The run in every face returns to the whole seed**, relabelled. -/
theorem isSeedRun_surfaceRun (hT : ∀ f, Injective (T.side f))
    (hM : ∀ i j, ks.foldl (matrixMutation id) (innerArrows m) (reflectVertex i) (reflectVertex j)
      = innerArrows m i j + ∑ k, sideArrow k i j)
    {C : Quot (VertexGlued T.side m) ≃ Quot (VertexGlued T.side m) → Prop}
    (hC : C (vertexReflect T)) :
    IsSeedRunWith T.side T.side m C (surfaceRun T ks hks) (innerReflect T) := by
  refine ⟨vertexReflect T, hC, fun _ => rfl, fun a b hab => ?_⟩
  have h := isAmalgam_faces.foldl (forall_blockList (F := F) hks)
    (isCoherentRun_blockDiagonal (injective_faceVertex (T := T) hT) _ _)
  rw [map_val_surfaceRun, h.eq_add, foldl_blockList ks (Finset.nodup_toList _),
    amalgamate_blockDiagonal, Matrix.zero_apply, zero_add, vertexExchange_apply]
  refine Eq.trans ?_ (add_zero _)
  rw [← sum_sideArrow_eq_zero T (a := a) (b := b) hab, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_add_distrib]
  refine (Equiv.sum_comp reflectVertex _).symm.trans (sum_congr rfl fun p _ => ?_)
  rw [← sum_add_distrib]
  refine (Equiv.sum_comp reflectVertex _).symm.trans (sum_congr rfl fun r _ => ?_)
  have key : ∀ (c : Quot (VertexGlued T.side m)) (q : TriangleVertex m),
      Quot.mk _ (f, reflectVertex q) = vertexReflect T c ↔ Quot.mk _ (f, q) = c :=
    fun c q => (vertexReflect T).apply_eq_iff_eq (x := Quot.mk _ (f, q)) (y := c)
  simp only [key, Finset.mem_toList, mem_univ, if_true, hM]
  split_ifs <;> simp [innerArrows]

variable {K : Type*} [Field K] {x : InnerVertex T.side m → K} {y : F → TriangleVertex m → K}

open Classical in
/-- The quotient of the coordinates and the values in the faces. -/
private def restFactor (x : InnerVertex T.side m → K) (y : F → TriangleVertex m → K)
    (a : Quot (VertexGlued T.side m)) : K :=
  Function.extend (fun u : InnerVertex T.side m => u.1) x 1 a /
    ∏ i with faceVertex T i = a, y i.2 i.1

open Classical in
/-- An extended value is the product of the values in the faces and a remaining factor. -/
private theorem extend_eq_mul (hy : ∀ f p, y f p ≠ 0) (a : Quot (VertexGlued T.side m)) :
    Function.extend (fun u : InnerVertex T.side m => u.1) x 1 a =
      restFactor x y a * ∏ i with faceVertex T i = a, y i.2 i.1 := by
  rw [restFactor, div_mul_cancel₀]
  exact prod_ne_zero_iff.2 fun i _ => hy _ _

open Classical in
/-- The remaining factor at a point inside a face is one. -/
private theorem restFactor_eq_one (hy : ∀ f p, y f p ≠ 0)
    (hint : ∀ q hq, x (interiorVertex T q hq) = y q.2 q.1) {u : TriangleVertex m × F}
    (hu : ∀ j, faceWeight u.1 j ≠ 0) : restFactor x y (faceVertex T u) = 1 := by
  have hs : ({i | faceVertex T i = faceVertex T u} : Finset (TriangleVertex m × F)) = {u} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
    exact ⟨eq_of_faceVertex_eq hu, fun e => e ▸ rfl⟩
  rw [restFactor, hs, prod_singleton, show faceVertex T u = (interiorVertex T u hu).1 from rfl,
    (injective_val (T := T)).extend_apply, hint u hu,
    div_self (hy _ _)]

open Classical in
/-- **A regular run on the surface is regular in each face.** -/
theorem isRegularRun_face (hT : ∀ f, Injective (T.side f)) (hy : ∀ f p, y f p ≠ 0)
    (hint : ∀ q hq, x (interiorVertex T q hq) = y q.2 q.1)
    (hreg : IsRegularRun (mTriangulationExchange T m) (surfaceRun T ks hks) x) (f : F) :
    IsRegularRun (innerArrows m) ks (y f) := by
  have h := isRegularRun_injective (injective_val (T := T)) (surfaceRun T ks hks)
    (η := vertexExchange T.side m)
    (ε' := mTriangulationExchange T m)
    (fun a b => by rw [mTriangulationExchange_eq_submatrix]; rfl)
    (Function.extend (fun u : InnerVertex T.side m => u.1) x 1)
  rw [map_val_surfaceRun] at h
  simp only [(injective_val (T := T)).extend_apply] at h
  exact (isAmalgam_faces.isRegularRun (fun u hu => restFactor_eq_one hy hint hu)
    (forall_blockList hks) (isCoherentRun_blockDiagonal (injective_faceVertex hT) _ _)
    (extend_eq_mul hy) (h.2 hreg)).of_blockList ks (Finset.nodup_toList _) f
      (Finset.mem_toList.2 (mem_univ f))

open Classical in
/-- The coordinates after the run, class by class. -/
theorem xMutationRun_surfaceRun (hT : ∀ f, Injective (T.side f)) (hy : ∀ f p, y f p ≠ 0)
    (hint : ∀ q hq, x (interiorVertex T q hq) = y q.2 q.1) (v : InnerVertex T.side m) :
    xMutationRun (mTriangulationExchange T m) (surfaceRun T ks hks) x v =
      x v / (∏ i with faceVertex T i = v.1, y i.2 i.1) *
        ∏ i with faceVertex T i = v.1, xMutationRun (innerArrows m) ks (y i.2) i.1 := by
  have h := xMutationRun_injective (injective_val (T := T)) (surfaceRun T ks hks)
    (η := vertexExchange T.side m)
    (ε' := mTriangulationExchange T m)
    (fun a b => by rw [mTriangulationExchange_eq_submatrix]; rfl)
    (Function.extend (fun u : InnerVertex T.side m => u.1) x 1) v
  rw [map_val_surfaceRun] at h
  simp only [(injective_val (T := T)).extend_apply] at h
  rw [← h, isAmalgam_faces.xMutationRun_eq (fun u hu => restFactor_eq_one hy hint hu)
    (forall_blockList hks) (isCoherentRun_blockDiagonal (injective_faceVertex hT) _ _)
    (extend_eq_mul hy), restFactor, (injective_val (T := T)).extend_apply,
    xMutationRun_blockList ks (Finset.nodup_toList _)]
  simp

/-- **The coordinates inside a face after the run and the relabelling.** -/
theorem faceValues_surfaceRun (hT : ∀ f, Injective (T.side f)) (hy : ∀ f p, y f p ≠ 0)
    (hint : ∀ q hq, x (interiorVertex T q hq) = y q.2 q.1) {f : F} {p : TriangleVertex m}
    {w : TripleIndex m} (hw : faceWeight p = w.1)
    (hp : ∀ j, faceWeight (reflectVertex p) j ≠ 0) :
    faceValues T (fun v => xMutationRun (mTriangulationExchange T m) (surfaceRun T ks hks) x
        (innerReflect T v)) f w =
      xMutationRun (innerArrows m) ks (y f) (reflectVertex p) := by
  classical
  have hv : (innerFaceVertex T f w).1 = Quot.mk _ (f, p) :=
    congrArg (fun q => Quot.mk _ (f, q)) (ext_faceWeight (congrFun (by simp [hw])))
  have he : innerReflect T (innerFaceVertex T f w) =
      interiorVertex T (reflectVertex p, f) hp := Subtype.ext (by
    show vertexReflect T (innerFaceVertex T f w).1 = _
    rw [hv, vertexReflect_mk]; rfl)
  show xMutationRun _ _ x (innerReflect T _) = _
  rw [xMutationRun_surfaceRun hT hy hint, he]
  have hs : ({i | faceVertex T i = (interiorVertex T (reflectVertex p, f) hp).1} :
      Finset (TriangleVertex m × F)) = {(reflectVertex p, f)} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
    exact ⟨eq_of_faceVertex_eq hp, fun e => e ▸ rfl⟩
  rw [hs, prod_singleton, prod_singleton, hint _ hp, div_self (hy _ _), one_mul]

/-- **The coordinates on a glued side after the run and the relabelling.** -/
theorem sideValues_surfaceRun (hT : ∀ f, Injective (T.side f)) (hy : ∀ f p, y f p ≠ 0)
    (hint : ∀ q hq, x (interiorVertex T q hq) = y q.2 q.1) {q q' : F × Fin 3}
    (hq : T.IsMate q q') {a b : ℕ} (h : a + b = m ∧ a < m ∧ b < m) :
    sideValues T (fun v => xMutationRun (mTriangulationExchange T m) (surfaceRun T ks hks) x
        (innerReflect T v)) q a =
      sideValues T x q b /
          (y q.1 (sideVertex (a := b) (b := a) (by omega) q.2) * y q'.1 (sideVertex h q'.2)) *
        (xMutationRun (innerArrows m) ks (y q.1) (sideVertex (a := b) (b := a) (by omega) q.2) *
          xMutationRun (innerArrows m) ks (y q'.1) (sideVertex h q'.2)) := by
  classical
  have hba : b + a = m ∧ b < m ∧ a < m := by omega
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  rw [sideValues, dif_pos ⟨ha, h.2.1, q', hq⟩, sideValues, dif_pos ⟨hb, h.2.2, q', hq⟩]
  have hv : ∀ c d (hc : 0 < c) (hcm : c < m) (hcd : c + d = m ∧ c < m ∧ d < m),
      (innerSideVertex T q ⟨q', hq⟩ hc hcm).1 = faceVertex T (sideVertex hcd q.2, q.1) :=
    fun c d hc hcm hcd => congrArg (fun r => Quot.mk _ (q.1, r))
      (eq_of_mem_side (k := q.2) (by simp [sideWeight_add_two])
        (faceWeight_sideVertex hcd q.2).2.2
        (by simp [sideWeight_self, (faceWeight_sideVertex hcd q.2).1]))
  have he : innerReflect T (innerSideVertex T q ⟨q', hq⟩ ha h.2.1) =
      innerSideVertex T q ⟨q', hq⟩ hb h.2.2 := Subtype.ext (by
    show vertexReflect T (innerSideVertex T q ⟨q', hq⟩ ha h.2.1).1 = _
    rw [hv a b ha h.2.1 h, hv b a hb h.2.2 hba, faceVertex, vertexReflect_mk,
      reflectVertex_sideVertex h hba]
    rfl)
  obtain ⟨f1, f2, f3⟩ := faceWeight_sideVertex hba q.2
  obtain ⟨g1, g2, g3⟩ := faceWeight_sideVertex h q'.2
  have hglue : faceVertex T (sideVertex h q'.2, q'.1) = faceVertex T (sideVertex hba q.2, q.1) :=
    Quot.sound ⟨q'.2, q.2, hq.1.symm, hq.2.symm, g3, f3, f1.trans g2.symm, f2.trans g1.symm⟩
  have hne : (sideVertex hba q.2, q.1) ≠ (sideVertex h q'.2, q'.1) := fun e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only at e1 e2
    refine hq.1 (Prod.ext e2 (hT q'.1 ?_))
    rw [← e2, hq.2, e2]
  have hs : ({i | faceVertex T i = faceVertex T (sideVertex hba q.2, q.1)} :
      Finset (TriangleVertex m × F)) =
        {(sideVertex hba q.2, q.1), (sideVertex h q'.2, q'.1)} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun e => ?_, ?_⟩
    · rcases (mk_eq_mk_iff T).1 e with e' | ⟨k, l, hne', hs', hi, hl, h1, h2⟩
      · exact Or.inl (Prod.ext (congrArg Prod.snd e') (congrArg Prod.fst e'))
      · obtain rfl : l = q.2 := add_right_cancel (eq_of_faceWeight_eq_zero hl f3)
        have hik : q' = (i.2, k) := hq.unique ⟨hne'.symm, hs'.symm⟩
        subst hik
        exact Or.inr (Prod.ext (eq_of_mem_side hi g3
          (by dsimp only at *; omega)) rfl)
    · rintro (rfl | rfl)
      exacts [rfl, hglue]
  rw [xMutationRun_surfaceRun hT hy hint, he, hv b a hb h.2.2 hba, hs, prod_pair hne,
    prod_pair hne]

end GarsideBaxter.DonaldsonThomas.Involution
