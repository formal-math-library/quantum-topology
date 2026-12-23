import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.CylinderCells
import Canon.StringNet.Loop

/-!
# The vertex with loops under a renaming of darts

A map of darts that follows the sides of one face of a cell decomposition around one face of
another, and keeps the signs, the colours of the strands and the colours of the loops there,
identifies the vertices of the two faces with loops added.

## Main results

* `FurtherTheory.StringNet.thread_heq`: threading strands under a renaming of the legs.
* `FurtherTheory.StringNet.cornerVertex_heq`: the vertex with loops under a renaming of darts.
-/

universe v u t t'

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous _root_.StringNet

section Congr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A tensor product of morphisms depends only on its factors. -/
theorem tensorHom_heq {A A' B B' Y Y' Z Z' : C} (hA : A = A') (hB : B = B') (hY : Y = Y')
    (hZ : Z = Z') {f : A ⟶ B} {f' : A' ⟶ B'} (hf : HEq f f') {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (hg : HEq g g') : HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst hA hB hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

omit [MonoidalCategory C] in
/-- A composite depends only on its factors. -/
theorem comp_heq {A A' B B' Z Z' : C} (hA : A = A') (hB : B = B') (hZ : Z = Z')
    {f : A ⟶ B} {f' : A' ⟶ B'} (hf : HEq f f') {g : B ⟶ Z} {g' : B' ⟶ Z'} (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hA hB hZ
  rw [eq_of_heq hf, eq_of_heq hg]

/-- One step of threading depends only on its morphisms. -/
theorem threadStep_heq {P A S P' W W' P'' Q B T Q' U U' Q'' : C} (hP : P = Q) (hA : A = B)
    (hS : S = T) (hP' : P' = Q') (hW : W = U) (hW' : W' = U') (hP'' : P'' = Q'')
    {κ : 𝟙_ C ⟶ S ⊗ P'} {κ' : 𝟙_ C ⟶ T ⊗ Q'} (hκ : HEq κ κ') {t : P' ⊗ W ⟶ W' ⊗ P''}
    {t' : Q' ⊗ U ⟶ U' ⊗ Q''} (ht : HEq t t') :
    HEq (threadStep (A := A) (P := P) κ t) (threadStep (A := B) (P := Q) κ' t') := by
  subst hP hA hS hP' hW hW' hP''
  rw [eq_of_heq hκ, eq_of_heq ht]

variable {ι : Type t} {ι' : Type t'} {s : ι → ι} {s' : ι' → ι'} {φ : ι → ι'} {p : ι → Prop}
  (hp : ∀ j, p j → p (s j)) (hs : ∀ j, p j → φ (s j) = s' (φ j))

include hp hs

/-- The renamed orbit. -/
theorem iterate_rename (n : ℕ) {i : ι} (hi : p i) :
    φ (s^[n] i) = s'^[n] (φ i) ∧ List.iterate s' (φ i) n = (List.iterate s i n).map φ := by
  induction n generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih (hp i hi)
    rw [hs i hi] at h₁ h₂
    refine ⟨h₁, ?_⟩
    change φ i :: List.iterate s' (s' (φ i)) n = φ i :: (List.iterate s (s i) n).map φ
    rw [h₂]

/-- Products of equal objects along an orbit and along the renamed orbit are equal. -/
theorem listObj_iterate_eq {A : ι → C} {A' : ι' → C} (hA : ∀ j, p j → A j = A' (φ j)) (n : ℕ)
    {i : ι} (hi : p i) :
    listObj A (List.iterate s i n) = listObj A' (List.iterate s' (φ i) n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h := ih (hp i hi)
    rw [hs i hi] at h
    change A i ⊗ _ = A' (φ i) ⊗ _
    rw [hA i hi, h]

/-- Products of equal morphisms along an orbit and along the renamed orbit are equal. -/
theorem listMap_iterate_heq {A B : ι → C} {A' B' : ι' → C} (hA : ∀ j, p j → A j = A' (φ j))
    (hB : ∀ j, p j → B j = B' (φ j)) {g : ∀ j, A j ⟶ B j} {g' : ∀ j, A' j ⟶ B' j}
    (hg : ∀ j, p j → HEq (g j) (g' (φ j))) (n : ℕ) {i : ι} (hi : p i) :
    HEq (listMap g (List.iterate s i n)) (listMap g' (List.iterate s' (φ i) n)) := by
  induction n generalizing i with
  | zero => exact HEq.rfl
  | succ n ih =>
    change HEq (g i ⊗ₘ listMap g (List.iterate s (s i) n))
      (g' (φ i) ⊗ₘ listMap g' (List.iterate s' (s' (φ i)) n))
    rw [← hs i hi]
    exact tensorHom_heq (hA i hi) (hB i hi)
      (listObj_iterate_eq hp hs hA n (hp i hi))
      (listObj_iterate_eq hp hs hB n (hp i hi)) (hg i hi) (ih (hp i hi))

/-- Threading strands between the legs of a vertex and of the renamed vertex. -/
theorem thread_heq {A P S : ι → C} {A' P' S' : ι' → C} (hA : ∀ j, p j → A j = A' (φ j))
    (hP : ∀ j, p j → P j = P' (φ j)) (hS : ∀ j, p j → S j = S' (φ j))
    {κ : ∀ j, 𝟙_ C ⟶ S j ⊗ P (s j)} {κ' : ∀ j, 𝟙_ C ⟶ S' j ⊗ P' (s' j)}
    (hκ : ∀ j, p j → HEq (κ j) (κ' (φ j))) (n : ℕ) {i : ι} (hi : p i) :
    HEq (thread (A := A) s κ n i) (thread (A := A') s' κ' n (φ i)) := by
  induction n generalizing i with
  | zero =>
    have key : ∀ {X Y : C}, X = Y →
        HEq ((ρ_ X).hom ≫ (λ_ X).inv) ((ρ_ Y).hom ≫ (λ_ Y).inv) := by
      rintro X _ rfl
      rfl
    exact key (hP i hi)
  | succ n ih =>
    have hq : ∀ j, p j → ((P j ⊗ A j) ⊗ S j) = ((P' (φ j) ⊗ A' (φ j)) ⊗ S' (φ j)) := fun j hj =>
      by rw [hP j hj, hA j hj, hS j hj]
    have h1 := listObj_iterate_eq hp hs hA n (hp i hi)
    have h2 := listObj_iterate_eq hp hs (A := fun j => (P j ⊗ A j) ⊗ S j)
      (A' := fun j => (P' j ⊗ A' j) ⊗ S' j) hq n (hp i hi)
    have hn : p (s^[n] (s i)) := by
      have : ∀ (m : ℕ) (j : ι), p j → p (s^[m] j) := fun m => by
        induction m with
        | zero => exact fun j hj => hj
        | succ m hm => exact fun j hj => hm _ (hp j hj)
      exact this n _ (hp i hi)
    have h3 : P (s^[n] (s i)) = P' (s'^[n] (s' (φ i))) := by
      rw [hP _ hn, (iterate_rename hp hs n (hp i hi)).1, hs i hi]
    have iht := ih (hp i hi)
    rw [hs i hi] at h1 h2 iht
    exact threadStep_heq (hP i hi) (hA i hi) (hS i hi)
      (by rw [hP _ (hp i hi), hs i hi]) h1 h2 h3 (hκ i hi) iht

end Congr

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coevaluation depends only on the object. -/
theorem coevaluation_heq {X Y : C} (h : X = Y) :
    HEq (η_ X (Xᘁ : C)) (η_ Y (Yᘁ : C)) := by
  subst h
  rfl

/-- The action of a pair of morphisms on a signed strand depends only on the pair. -/
theorem signedMap_heq {b b' : Bool} (hb : b = b') {X X' Y Y' : C} (hX : X = X') (hY : Y = Y')
    {g : X ⟶ Y} {g' : X' ⟶ Y'} (hg : HEq g g') {k : Y ⟶ X} {k' : Y' ⟶ X'} (hk : HEq k k') :
    HEq (signedMap b g k) (signedMap b' g' k') := by
  subst hb hX hY
  rw [eq_of_heq hg, eq_of_heq hk]

/-- The signed strand depends only on the sign and the colour. -/
theorem signed_eq {b b' : Bool} (hb : b = b') {X X' : C} (hX : X = X') :
    signed b X = signed b' X' := by rw [hb, hX]

variable [PivotalCategoryB C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'} (hbase : ∀ f, M.face (base f) = f)
  {φ : D → D'} {f : F} {f' : F'} {a : V → C} {a' : V' → C} {X : E → C} {X' : E' → C}
  (hnext : ∀ d, M.face d = f → φ ((M.rot⁻¹ * M.flip) d) = (M'.rot⁻¹ * M'.flip) (φ d))
  (hinj : ∀ d d', M.face d = f → M.face d' = f → φ d = φ d' → d = d')
  (hfirst : φ (base f) = base' f') (ho : ∀ d, M.face d = f → o'.1 (φ d) = o.1 d)
  (ha : ∀ d, M.face d = f → a' (M'.vert (φ d)) = a (M.vert d))
  (hX : ∀ d, M.face d = f → X' (M'.edge (φ d)) = X (M.edge d))

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The next side of a face is a side of the face. -/
theorem face_next (M : CombinatorialMapB D V E F) {f : F} (d : D) (hd : M.face d = f) :
    M.face ((M.rot⁻¹ * M.flip) d) = f :=
  ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hd

include hbase hnext hinj hfirst in
omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The two faces have as many sides. -/
theorem minimalPeriod_rename :
    Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f') =
      Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) := by
  have hit : ∀ n, M.face ((⇑(M.rot⁻¹ * M.flip))^[n] (base f)) = f ∧
      (⇑(M'.rot⁻¹ * M'.flip))^[n] (base' f') = φ ((⇑(M.rot⁻¹ * M.flip))^[n] (base f)) := by
    intro n
    induction n with
    | zero => exact ⟨hbase f, hfirst.symm⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨face_next M _ ih.1, by rw [ih.2, hnext _ ih.1]⟩
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [(hit n).2, ← hfirst]
  exact ⟨fun h => hinj _ _ (hit n).1 (hbase f) h, fun h => congrArg φ h⟩

include hbase hnext hinj hfirst ho hX in
omit [PivotalCategoryB C] in
/-- The product of the colours along a face is that along the renamed face. -/
theorem boundaryWord_rename :
    boundaryWord M' o' base' X' f' = boundaryWord M o base X f := by
  have h := listObj_iterate_eq (p := fun j => M.face j = f) (fun j => face_next M j) hnext
    (A := leg M o X) (A' := leg M' o' X')
    (fun j hj => signed_eq (ho j hj).symm (hX j hj).symm)
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (hbase f)
  rw [hfirst] at h
  exact (h.trans (by rw [boundaryWord, walk, minimalPeriod_rename hbase hnext hinj hfirst])).symm

include hnext ho ha hX in
omit [PivotalCategoryB C] in
/-- The colour of a strand with loops next to it is that of the renamed strand. -/
theorem loopColour_rename {d : D} (hd : M.face d = f) :
    loopColour o' a' X' (M'.edge (φ d)) = loopColour o a X (M.edge d) := by
  have h2 : a' (M'.vert ((M'.rot⁻¹ * M'.flip) (φ d))) =
      a (M.vert ((M.rot⁻¹ * M.flip) d)) := by rw [← hnext d hd]; exact ha _ (face_next M d hd)
  cases h : o.1 d with
  | true =>
    rw [loopColour, loopColour, posDart_edge_of_pos M o h,
      posDart_edge_of_pos M' o' ((ho d hd).trans h), ha d hd, h2, hX d hd]
  | false =>
    rw [loopColour, loopColour, posDart_edge_of_neg M o h,
      posDart_edge_of_neg M' o' ((ho d hd).trans h), vert_next_flip, vert_next_flip,
      vert_flip_eq_vert_next, vert_flip_eq_vert_next, ha d hd, h2, hX d hd]

include hnext ho ha hX in
/-- The identification of a leg with the loops next to it is that of the renamed leg. -/
theorem loopConv_rename {d : D} (hd : M.face d = f) :
    HEq (loopConv o a X d) (loopConv o' a' X' (φ d)) := by
  have h1 := (ha d hd).symm
  have h2 : a (M.vert ((M.rot⁻¹ * M.flip) d)) =
      a' (M'.vert ((M'.rot⁻¹ * M'.flip) (φ d))) := by
    rw [← hnext d hd]
    exact (ha _ (face_next M d hd)).symm
  have h3 := (hX d hd).symm
  have h4 := (loopColour_rename hnext ho ha hX hd).symm
  suffices key : ∀ b b' (hb : o.1 d = b) (hb' : o'.1 (φ d) = b'), b = b' →
      HEq (loopConvAux o a X d b hb) (loopConvAux o' a' X' (φ d) b' hb') from
    key _ _ rfl rfl (ho d hd).symm
  have cast_heq : ∀ {P P' Q Q' : C} (e : P = Q) (e' : P' = Q'), P = P' →
      HEq (eqToHom e) (eqToHom e') := by
    rintro P P' Q Q' rfl rfl rfl
    rfl
  have neg_heq : ∀ {T T' Z Z' H H' : C}, T = T' → Z = Z' → H = H' →
      HEq (negConv T Z H) (negConv T' Z' H') := by
    rintro T _ Z _ H _ rfl rfl rfl
    rfl
  rintro b _ hb hb' rfl
  cases b with
  | true =>
    dsimp only [loopConvAux]
    exact cast_heq _ _ (by rw [h1, h2, h3])
  | false =>
    dsimp only [loopConvAux]
    exact comp_heq (by rw [h1, h2, h3]) (by rw [h1, h2, h3]) (congrArg (signed false) h4)
      (neg_heq h1 h3 h2) (cast_heq _ _ (by rw [h1, h2, h3]))

include hbase hnext hinj hfirst ho ha hX in
/-- **The vertex with loops under a renaming of darts.** -/
theorem cornerVertex_heq {ψ : 𝟙_ C ⟶ boundaryWord M o base X f}
    {ψ' : 𝟙_ C ⟶ boundaryWord M' o' base' X' f'} (hψ : HEq ψ ψ') :
    HEq (cornerVertex o base a (fun _ => η_ _ _) X f ψ)
      (cornerVertex o' base' a' (fun _ => η_ _ _) X' f' ψ') := by
  have hp : ∀ j, M.face j = f → M.face ((M.rot⁻¹ * M.flip) j) = f := fun j => face_next M j
  have hN := minimalPeriod_rename hbase hnext hinj hfirst
  let n := Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)
  have hlist : List.iterate (⇑(M'.rot⁻¹ * M'.flip)) (φ (base f)) n = walk M' (base' f') := by
    rw [walk, hN, hfirst]
  have hA : ∀ j, M.face j = f → leg M o X j = leg M' o' X' (φ j) := fun j hj =>
    signed_eq (ho j hj).symm (hX j hj).symm
  have hP : ∀ j, M.face j = f → ((a (M.vert j))ᘁ : C) = ((a' (M'.vert (φ j)))ᘁ : C) :=
    fun j hj => by rw [ha j hj]
  have hS : ∀ j, M.face j = f → a (M.vert ((M.rot⁻¹ * M.flip) j)) =
      a' (M'.vert ((M'.rot⁻¹ * M'.flip) (φ j))) := fun j hj => by
    rw [← hnext j hj]
    exact (ha _ (hp j hj)).symm
  have hi := hbase f
  have ht := thread_heq (A := leg M o X) (P := fun j => ((a (M.vert j))ᘁ : C))
    (S := fun j => a (M.vert ((M.rot⁻¹ * M.flip) j))) (A' := leg M' o' X')
    (P' := fun j => ((a' (M'.vert j))ᘁ : C))
    (S' := fun j => a' (M'.vert ((M'.rot⁻¹ * M'.flip) j))) hp hnext hA hP hS
    (κ := fun _ => η_ _ _) (κ' := fun _ => η_ _ _) (fun j hj => coevaluation_heq (hS j hj)) n hi
  have hW := listObj_iterate_eq hp hnext (A := leg M o X) (A' := leg M' o' X') hA n hi
  have hW' := listObj_iterate_eq hp hnext
    (A := fun j => (((a (M.vert j))ᘁ : C) ⊗ leg M o X j) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) j)))
    (A' := fun j => (((a' (M'.vert j))ᘁ : C) ⊗ leg M' o' X' j) ⊗
      a' (M'.vert ((M'.rot⁻¹ * M'.flip) j)))
    (fun j hj => by rw [hP j hj, hS j hj, hA j hj]) n hi
  have hconv := listMap_iterate_heq hp hnext
    (A := fun j => (((a (M.vert j))ᘁ : C) ⊗ leg M o X j) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) j)))
    (A' := fun j => (((a' (M'.vert j))ᘁ : C) ⊗ leg M' o' X' j) ⊗
      a' (M'.vert ((M'.rot⁻¹ * M'.flip) j)))
    (B := leg M o (loopColour o a X)) (B' := leg M' o' (loopColour o' a' X'))
    (fun j hj => by rw [hP j hj, hS j hj, hA j hj])
    (fun j hj => signed_eq (ho j hj).symm (loopColour_rename hnext ho ha hX hj).symm)
    (fun j hj => loopConv_rename hnext ho ha hX hj) n hi
  have hb : a (M.vert (base f)) = a' (M'.vert (base' f')) := by
    rw [← hfirst]
    exact (ha _ (hbase f)).symm
  have hm : ∀ {X X' : C}, X = X' → HEq (pivotalCoevaluation X) (pivotalCoevaluation X') := by
    rintro X _ rfl
    rfl
  have he : ∀ {R R' Z Z' : C} (e : R = (Zᘁ : C) ⊗ Z) (e' : R' = (Z'ᘁ : C) ⊗ Z'), Z = Z' →
      HEq (eqToHom e ≫ ε_ Z (Zᘁ : C)) (eqToHom e' ≫ ε_ Z' (Z'ᘁ : C)) := by
    rintro R R' Z _ rfl rfl rfl
    rfl
  have dress : ∀ {W W' P₀ Q₀ L L' P₁ Q₁ : C}, W = W' → P₀ = Q₀ → L = L' → P₁ = Q₁ →
      ∀ {R R' : C}, R = R' →
      ∀ {ψ : 𝟙_ C ⟶ W} {ψ' : 𝟙_ C ⟶ W'} (_ : HEq ψ ψ') {t : P₀ ⊗ W ⟶ L ⊗ P₁}
      {t' : Q₀ ⊗ W' ⟶ L' ⊗ Q₁} (_ : HEq t t') {cl : 𝟙_ C ⟶ P₀ ⊗ R} {cl' : 𝟙_ C ⟶ Q₀ ⊗ R'}
      (_ : HEq cl cl') {ev : P₁ ⊗ R ⟶ 𝟙_ C} {ev' : Q₁ ⊗ R' ⟶ 𝟙_ C} (_ : HEq ev ev'),
      HEq (cl ≫ ((ρ_ P₀).inv ≫ P₀ ◁ ψ ≫ t) ▷ R ≫ (α_ L P₁ R).hom ≫ L ◁ ev ≫ (ρ_ L).hom)
        (cl' ≫ ((ρ_ Q₀).inv ≫ Q₀ ◁ ψ' ≫ t') ▷ R' ≫ (α_ L' Q₁ R').hom ≫ L' ◁ ev' ≫
          (ρ_ L').hom) := by
    rintro W _ P₀ _ L _ P₁ _ rfl rfl rfl rfl R _ rfl ψ ψ' h t t' h' cl cl' h'' ev ev' h'''
    rw [eq_of_heq h, eq_of_heq h', eq_of_heq h'', eq_of_heq h''']
  have hlen : Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f') = n := hN
  rw [hfirst] at ht hW hW' hconv
  have hQ : ((a (M.vert ((⇑(M.rot⁻¹ * M.flip))^[n] (base f))))ᘁ : C) =
      ((a' (M'.vert ((⇑(M'.rot⁻¹ * M'.flip))^[Function.minimalPeriod
        (⇑(M'.rot⁻¹ * M'.flip)) (base' f')] (base' f'))))ᘁ : C) := by
    rw [Function.iterate_minimalPeriod, Function.iterate_minimalPeriod, hb]
  have ht' := ht.trans (show HEq _ (thread (A := leg M' o' X')
      (P := fun j => ((a' (M'.vert j))ᘁ : C))
      (S := fun j => a' (M'.vert ((M'.rot⁻¹ * M'.flip) j))) (⇑(M'.rot⁻¹ * M'.flip))
      (fun _ => η_ _ _) (Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f')) (base' f')) by
    rw [hlen])
  have hW₂ : boundaryWord M o base X f = boundaryWord M' o' base' X' f' :=
    hW.trans (by rw [boundaryWord, walk, hlen])
  have hW₃ := hW'.trans (congrArg (fun m => listObj (fun j => (((a' (M'.vert j))ᘁ : C) ⊗
      leg M' o' X' j) ⊗ a' (M'.vert ((M'.rot⁻¹ * M'.flip) j)))
    (List.iterate (⇑(M'.rot⁻¹ * M'.flip)) (base' f') m)) hlen.symm)
  have hW₄ : boundaryWord M o base (loopColour o a X) f =
      boundaryWord M' o' base' (loopColour o' a' X') f' :=
    (listObj_iterate_eq hp hnext (A := leg M o (loopColour o a X))
      (A' := leg M' o' (loopColour o' a' X'))
      (fun j hj => signed_eq (ho j hj).symm (loopColour_rename hnext ho ha hX hj).symm) n hi).trans
      (by rw [boundaryWord, walk, hlen, hfirst])
  have hconv' := hconv.trans (show HEq _ (listMap (loopConv o' a' X') (walk M' (base' f'))) by
    rw [walk, hlen])
  dsimp only [cornerVertex, cornerDress, dressWord]
  exact comp_heq rfl hW₃ hW₄
    (dress hW₂ (by rw [hb]) hW₃ hQ hb hψ ht' (hm hb) (he _ _ hb)) hconv'

end Vertex

end FurtherTheory.StringNet
