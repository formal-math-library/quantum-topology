/-
Drawings of spheres that lines pierce inside one region.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleWordUnique
import Canon.Lemmas.FurtherTheory.RTDefect.LineDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.PiercedSphere
import Canon.Lemmas.FurtherTheory.RTDefect.Puncture
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLine
import Canon.Lemmas.FurtherTheory.RTDefect.SphereClasses
import Canon.Lemmas.FurtherTheory.RTDefect.StarOrder
import Canon.Lemmas.Supplements.RTDefect.Punctured

/-!
# Several lines at one point

Inside a region any number of lines may arrive at a point and any number leave it.

## Main results

* `FurtherTheory.RTDefect.exists_parallelDrawing`: the sphere around the point is drawn with the
  lines in two rows.
* `FurtherTheory.RTDefect.nonempty_linearEquiv_rows`: the morphisms between these rows are those of
  the region.
-/

open CategoryTheory MonoidalCategory TensorCat Finset
open DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

variable {D : DefectTQFT.DefectData.{u} 3}

/-- A line whose circle lies in one region is folded to this region. -/
theorem fold_eq_inl (A : AdjacencyReading D) {x : D.Label 1} {r : D.Label 3}
    {T : StratifiedComplex D.Label 2} (hT : Class.mk T = D.adjacency 1 x 1)
    (hr : ∀ s y, T.label s = some y → y = ⟨3, r⟩) : A.fold x = .inl r := by
  obtain ⟨S, hS, a, l, hl, ⟨ψ⟩⟩ := A.line_sphere x
  have hr' (p : S.Space) : S.labelAt p = some ⟨3, r⟩ := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 p.2.2.2.1
    obtain ⟨s, hs⟩ := (class_mk_eq_mk_iff.1 (hS.trans hT.symm)).exists_label ⟨_, hy⟩
    exact hy.trans (congrArg some (hr _ _ hs))
  have hq {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 5) :
      markLabel (circleMark A.source A.target a l) (squareLoop t) = some ⟨3, r⟩ := by
    have h := ψ.labelAt_eq (ψ.toHomeomorph.symm ⟨_, squareLoop_mem_middleSquare h₀ h₁⟩)
    rw [ψ.toHomeomorph.apply_symm_apply] at h
    exact h.symm.trans (hr' _)
  rcases Nat.eq_zero_or_pos l.length with h | h
  · obtain rfl := List.length_eq_zero_iff.1 h
    have h := hq le_rfl (by norm_num)
    rw [markLabel, circleMark_nil] at h
    rw [hl, if_pos rfl]
    exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2)
  · have h' := hq (slot_mem h).1.le (by linarith [(slot_mem h).2])
    rw [markLabel, circleMark_slot h] at h'
    exact absurd (congrArg (fun y : Σ i, D.Label i => (y.1 : ℕ)) (Option.some.inj h'))
      (by simp [Mark.stratum])


/-- The circle around a line without walls is in one region. -/
theorem eq_of_circleLabel {L : Fin 4 → Type u} {wall : Fin 0 → L 2 × ℤˣ} {r : L 3} {s : Finset ℕ}
    {y : Σ i, L i} (h : circleLabel wall (fun _ => r) s = some y) : y = ⟨3, r⟩ := by
  simp only [circleLabel, circleVertexLabel] at h
  split_ifs at h with _ _ h'
  · exact (Option.some.inj h).symm
  · exact (Nat.not_lt_zero _ h'.1).elim
  · exact (Option.some.inj h).symm
  · exact (Option.some.inj h).symm

/-- A list with two more entries than `a + b` is split at two of them. -/
theorem exists_split {l : List ℕ} {a b : ℕ} (hl : l.length = a + b + 2) :
    ∃ p M q N, l = p :: M ++ q :: N ∧ M.length = a ∧ N.length = b := by
  match l, hl with
  | p :: l, hl =>
    simp only [List.length_cons] at hl
    have h := List.take_append_drop a l
    match hd : l.drop a with
    | [] => 
      have := congrArg List.length hd
      simp at this
      omega
    | q :: N =>
      have := congrArg List.length hd
      simp at this
      exact ⟨p, l.take a, q, N, by rw [List.cons_append, ← hd, h], by simp; omega, by omega⟩

/-- In a list with two different ends every other entry has two neighbours. -/
theorem exists_infix {p q : ℕ} {M : List ℕ} (i : Fin M.length) :
    ∃ l r, [l, M[i], r] <:+: p :: M ++ [q] := by
  have h : (p :: M ++ [q]).length = M.length + 2 := by simp
  have hi := i.isLt
  refine ⟨(p :: M ++ [q])[i], (p :: M ++ [q])[(i : ℕ) + 2], (p :: M ++ [q]).take i,
    (p :: M ++ [q]).drop (i + 3), ?_⟩
  have hM : M[i] = (p :: M ++ [q])[(i : ℕ) + 1] := by simp
  rw [hM, List.append_assoc]
  conv_rhs => rw [← List.take_append_drop i (p :: M ++ [q])]
  rw [List.drop_eq_getElem_cons (i := i) (by omega),
    List.drop_eq_getElem_cons (i := i + 1) (by omega),
    List.drop_eq_getElem_cons (i := i + 2) (by omega)]
  rfl

/-- Consecutive entries of a cycle without repetitions are different. -/
theorem chain_ne_and {R : ℕ → ℕ → Prop} {a : ℕ} {l : List ℕ} (hl : l ≠ []) (hn : (a :: l).Nodup)
    (hc : Cycle.Chain R (a :: l : List ℕ)) :
    Cycle.Chain (fun u w => u ≠ w ∧ R u w) (a :: l : List ℕ) := by
  match l, hl with
  | b :: l, _ =>
    rw [Cycle.chain_coe_cons, List.cons_append, List.isChain_cons_cons] at hc ⊢
    have h : (b :: (l ++ [a])).Nodup :=
      (List.perm_append_singleton a (b :: l)).nodup_iff.2 hn
    refine ⟨⟨fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self), hc.1⟩, ?_⟩
    have hc := List.isChain_iff_getElem.1 hc.2
    exact List.isChain_iff_getElem.2 fun i hi =>
      ⟨fun e => absurd (h.getElem_inj_iff.1 e) (by omega), hc i hi⟩

/-- The two halves of a circle of edges, both from the left to the right. -/
theorem chain_rows {R : ℕ → ℕ → Prop} (hR : ∀ u w, R u w → R w u) {p q : ℕ} {M N : List ℕ}
    (hn : (p :: M ++ q :: N).Nodup) (hc : Cycle.Chain R (p :: M ++ q :: N : List ℕ)) {L : List ℕ}
    (hL : L = M ∨ L = N.reverse) : (p :: L ++ [q]).Nodup ∧ (p :: L ++ [q]).IsChain R := by
  have hc : (p :: M ++ q :: N ++ [p]).IsChain R := (Cycle.chain_coe_cons _ _ _).1 hc
  rcases hL with rfl | rfl
  · have h : p :: L ++ [q] <+: p :: L ++ q :: N := ⟨N, by simp⟩
    exact ⟨hn.sublist h.sublist, hc.infix (h.isInfix.trans (List.infix_append' [] _ _))⟩
  · have e : p :: N.reverse ++ [q] = (q :: N ++ [p]).reverse := by simp
    rw [e, List.nodup_reverse, List.isChain_reverse]
    refine ⟨?_, (hc.infix ⟨p :: M, [], by simp⟩).imp hR⟩
    have h : (p :: q :: N).Sublist (p :: M ++ q :: N) :=
      (List.sublist_append_right M (q :: N)).cons_cons p
    exact (List.perm_append_singleton p (q :: N)).nodup_iff.2 (hn.sublist h)

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The sphere around a point in the region `r` at which the lines `x false`, without walls, arrive
and the lines `x true` leave. -/
theorem exists_parallelDrawing (r : ι) {n : Bool → ℕ} {x : ∀ b, Fin (n b) → LineLabel P E}
    (hx : ∀ b i, (x b i).size = 0 ∧ ∀ a, (x b i).region a = r) :
    ∃ (d : EquatorialSphere P E) (hn : ∀ b, (d.marks b).length = n b),
      d.regions = insideRegions r 0 ∧ (∀ s w, d.sphere.label s ≠ some ⟨2, w⟩) ∧
      ∀ b (i : Fin (d.marks b).length),
        d.sphere.label {(d.marks b)[i]} = some ⟨1, x b (i.cast (hn b))⟩ ∧
        d.sphere.orient {(d.marks b)[i]} = if b then 1 else -1 := by
  have hx' (b i) : ∃ h M, x b i = regionLine (n := 0) (r := r) h Fin.elim0 M := by
    obtain ⟨m, h, list, M, hM⟩ := exists_eq_regionLine (x b i) r (hx b i).2
    obtain rfl : m = 0 := (congrArg LineLabel.size hM).symm.trans (hx b i).1
    obtain rfl : list = Fin.elim0 := funext fun i => i.elim0
    exact ⟨h, M, hM⟩
  choose h U hU using hx'
  obtain ⟨A⟩ := exists_adjacencyReading (higherData P E)
  obtain ⟨S, l, ⟨hS, hSK⟩, hSr, hl, hln, hlc⟩ := exists_regionSphere (higherData P E)
    (higherRegion P E r) (n true + n false)
  obtain ⟨p, M, q, N, rfl, hM, hN⟩ := exists_split hl
  have hlc := chain_ne_and (by simp) hln hlc
  let marks (b : Bool) : List ℕ := if b then M else N.reverse
  have hn (b : Bool) : (marks b).length = n b := by
    cases b
    exacts [List.length_reverse.trans hN, hM]
  have hrow (b : Bool) := chain_rows (fun u w h => ⟨h.1.symm, pair_comm u w ▸ h.2⟩) hln hlc
    (L := marks b) (by cases b <;> simp [marks])
  let e (z : Σ b, Fin (marks b).length) : ℕ := (marks z.1)[z.2]
  have hnear (z) : ∃ l r, [l, e z, r] <:+: p :: marks z.1 ++ [q] ∧ l ≠ r ∧
      (l ≠ e z ∧ {l, e z} ∈ S.faces) ∧ e z ≠ r ∧ {e z, r} ∈ S.faces := by
    obtain ⟨l, r, h⟩ := exists_infix (p := p) (q := q) z.2
    have h₁ := (hrow z.1).1.sublist h.sublist
    have h₂ := (hrow z.1).2.infix h
    simp only [List.isChain_cons_cons] at h₂
    refine ⟨l, r, h, fun e => ?_, h₂.1, h₂.2.1⟩
    simp [e] at h₁
  have he : Function.Injective e := by
    have hdis {u w : ℕ} (hu : u ∈ marks true) (hw : w ∈ marks false) : u ≠ w :=
      (List.nodup_append.1 hln).2.2 _ (List.mem_cons_of_mem _ hu) _
        (List.mem_cons_of_mem _ (List.mem_reverse.1 hw))
    rintro ⟨b, i⟩ ⟨b', j⟩ h
    rcases eq_or_ne b b' with rfl | hb
    · have h₁ := (hrow b).1
      rw [List.nodup_append, List.nodup_cons] at h₁
      exact congrArg _ (Fin.ext (h₁.1.2.getElem_inj_iff.1 h))
    · cases b <;> cases b'
      exacts [(hb rfl).elim, (hdis (List.getElem_mem _) (List.getElem_mem _) h.symm).elim,
        (hdis (List.getElem_mem _) (List.getElem_mem _) h).elim, (hb rfl).elim]
  let y (z : Σ b, Fin (marks b).length) : LineLabel P E :=
    regionLine (h z.1 (z.2.cast (hn _))) Fin.elim0 (U z.1 (z.2.cast (hn _)))
  have hfold : ∀ i, A.fold (y i) = .inl (higherRegion P E r) := fun i =>
    fold_eq_inl A (x := y i) rfl fun s z hz => eq_of_circleLabel hz
  have hlabel {u : Finset ℕ} (hu : u ∈ S.faces) : S.label u = some ⟨3, higherRegion P E r⟩ := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hu)
    rw [hy, hSr _ _ hy]
  have hv : ∀ i, S.label {e i} = some ⟨3, higherRegion P E r⟩ := fun z => by
    obtain ⟨l, r, -, -, -, -, h⟩ := hnear z
    exact hlabel (mem_vertices_of_mem h (mem_insert_self _ _))
  obtain ⟨T, hT, hTx, hTr⟩ := exists_piercedSphere A hS univ he hv hfold
    fun z => if z.1 then 1 else -1
  have hTr' {u : Finset ℕ} (hu : u ∈ S.faces) (h : ∀ z, u ≠ {e z}) : T.label u = some ⟨3, r⟩ :=
    (hTr u fun z _ => h z).1.trans (hlabel hu)
  have hfaces {u : Finset ℕ} : u ∈ T.faces ↔ u ∈ S.faces := by
    by_cases h : ∃ z, u = {e z}
    · obtain ⟨z, rfl⟩ := h
      rw [mem_faces, mem_faces, (hTx z (mem_univ z)).1, hv z]
      rfl
    · rw [mem_faces, mem_faces, (hTr u fun z _ h' => h ⟨z, h'⟩).1]
  have hTK : Supplements.IsRealisable T := hSK.congr (Set.ext fun _ => hfaces)
    fun u _ hu => (hTr u fun z _ h => by rw [h, card_singleton] at hu; omega).2
  have hcases {u : Finset ℕ} {c} (hc : T.label u = some c) :
      (∃ z, u = {e z} ∧ c = ⟨1, y z⟩) ∨ c = ⟨3, r⟩ := by
    by_cases h : ∃ z, u = {e z}
    · obtain ⟨z, rfl⟩ := h
      exact .inl ⟨z, rfl, Option.some.inj (hc.symm.trans (hTx z (mem_univ z)).1)⟩
    · exact .inr (Option.some.inj (hc.symm.trans
        (hTr' (hfaces.1 (mem_faces.2 (by rw [hc]; rfl))) fun z h' => h ⟨z, h'⟩)))
  have hwall {u : Finset ℕ} {c} (h : T.label u = some ⟨2, c⟩) : False := by
    rcases hcases h with ⟨z, -, h⟩ | h <;>
      exact absurd (congrArg (fun y : Σ i, HigherLabel P E i => (y.1 : ℕ)) h) (by norm_num)
  have hends (u : ℕ) (hu : u ∈ [p, q]) : T.label {u} = some ⟨3, r⟩ := by
    have hc := List.isChain_iff_getElem.1 ((Cycle.chain_coe_cons _ _ _).1 hlc)
    refine hTr' ?_ fun z h => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact mem_vertices_of_mem (hc 0 (by simp)).2 (by simp)
      · exact mem_vertices_of_mem (hc (M.length + 1) (by simp)).2 (by simp)
    · have h₁ := (hrow z.1).1
      have h₂ : e z ∈ marks z.1 := List.getElem_mem _
      rw [← singleton_injective h] at h₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rw [List.nodup_append, List.nodup_cons] at h₁
      rcases hu with rfl | rfl
      exacts [h₁.1.1 h₂, h₁.2.2 _ (List.mem_cons_of_mem _ h₂) _ (List.mem_singleton_self _) rfl]
  choose l w hlw hne hl hw using hnear
  have hmarks : (marks false ++ marks true).Nodup := by
    rw [List.cons_append, List.nodup_cons, List.nodup_append, List.nodup_cons] at hln
    exact List.nodup_append.2 ⟨List.nodup_reverse.2 hln.2.2.1.2, hln.2.1, fun a ha b hb e =>
      hln.2.2.2 b hb a (List.mem_cons_of_mem _ (List.mem_reverse.1 ha)) e.symm⟩
  have haround (b) (i : Fin (marks b).length) : IsAround T (e ⟨b, i⟩) (if b then 1 else -1)
      [w ⟨b, i⟩, l ⟨b, i⟩] := by
    have hmem {u : ℕ} (hu : e ⟨b, i⟩ ≠ u ∧ {e ⟨b, i⟩, u} ∈ S.faces) :
        u ∈ (T.link (e ⟨b, i⟩)).vertices :=
      mem_faces_link.2 ⟨by simpa using hu.1, singleton_nonempty u, hfaces.2 hu.2⟩
    obtain ⟨Q⟩ := exists_cyclicOrder (isDefectSphere_link hT
      (hfaces.2 (mem_vertices_of_mem (hw _).2 (mem_insert_self _ _)))) A.adjacency_surface
    exact ⟨fun u hu => (hwall hu.2.choose_spec).elim, Q.exists_star (hmem (hw _))
      (hmem ⟨(hl _).1.symm, pair_comm (l _) _ ▸ (hl _).2⟩) (hne _).symm (if b then 1 else -1)⟩
  refine ⟨{ sphere := T
            mem_defectSpheres := ⟨T, rfl, hT⟩
            regions := insideRegions r 0
            mem_regions := fun i => ?_
            marks := marks
            nodup_marks := hmarks
            mem_marks := fun u c hc => ?_
            exists_mark := fun u w h => (hwall h.2.choose_spec).elim
            strand := fun b i => .inl ⟨y ⟨b, i⟩, subset_rfl⟩
            tangent := fun b i => w ⟨b, i⟩
            around := fun _ _ => []
            isPuncture := fun b i => ⟨hTx ⟨b, i⟩ (mem_univ _), ⟨r, ?_⟩,
              ⟨fun u hu => (hwall hu.2.choose_spec).elim, (haround b i).2.imp fun _ h =>
                ⟨(List.Sublist.cons_cons _ (List.nil_sublist _)).trans h.1, h.2⟩⟩, .nil⟩
            surface := hTK.punctured hmarks
              (fun b i => StrandLabel.obj (.inl ⟨y ⟨b, i⟩, subset_rfl⟩)) fun b i => w ⟨b, i⟩
            isPunctured := Supplements.IsRealisable.isPunctured_punctured ..
            left := p
            right := q
            left_ne_right := fun h => (List.nodup_cons.1 hln).1 (h ▸ by simp)
            label_ends := fun u hu => ⟨r, hends u hu⟩
            chain_circle := ?_
            next := fun _ _ _ => []
            next_append := fun _ _ => rfl
            isAround := fun b i => ⟨l ⟨b, i⟩, hlw ⟨b, i⟩, haround b i⟩ }, hn, rfl, fun _ _ => hwall,
          fun b i => ?_⟩
  · constructor
    · intro hi
      obtain rfl := eq_of_mem_insideRegions hi
      exact ⟨{p}, hends p (by simp)⟩
    · rintro ⟨s, hs⟩
      rcases hcases hs with ⟨z, -, h⟩ | h
      · exact absurd (congrArg (fun y : Σ i, HigherLabel P E i => (y.1 : ℕ)) h) (by norm_num)
      · obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 h).2
        exact mem_insideRegions _ _
  · rcases hcases hc with ⟨z, h, -⟩ | h
    · obtain rfl := singleton_injective h
      rw [(hTx z (mem_univ z)).2]
      have : decide ((if z.1 then 1 else -1 : ℤˣ) = 1) = z.1 := by cases z.1 <;> decide
      rw [this]
      exact List.getElem_mem _
    · exact absurd (congrArg (fun y : Σ i, HigherLabel P E i => (y.1 : ℕ)) h) (by norm_num)
  · exact hTr' (hw _).2 fun z h' => (hw _).1 ((mem_singleton.1 (h' ▸ mem_insert_self _ _)).trans
      (mem_singleton.1 (h' ▸ mem_insert_of_mem (mem_singleton_self _))).symm)
  · have h : p :: marks true ++ q :: (marks false).reverse = p :: M ++ q :: N := by simp [marks]
    rw [h]
    exact hlc.imp fun u w huw => ⟨r, hTr' huw.2 fun z h' => huw.1 (by
      have h₁ := h' ▸ mem_insert_self u {w}
      have h₂ := h' ▸ mem_insert_of_mem (mem_singleton_self w)
      exact (mem_singleton.1 h₁).trans (mem_singleton.1 h₂).symm)⟩
  · rw [hU b (i.cast (hn b))]
    exact hTx ⟨b, i⟩ (mem_univ _)

variable {P E}

/-- A monoidal functor carries an ordered tensor product to that of the images of its members. -/
def orderedMapIso {A B : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
    [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] : ∀ {n : ℕ} {X : Fin n → A} {Y : Fin n → B},
      (∀ i, F.obj (X i) ≅ Y i) → (F.obj (orderedTensor X) ≅ orderedTensor Y)
  | 0, _, _, _ => (Functor.Monoidal.εIso F).symm
  | _ + 1, _, _, f => (Functor.Monoidal.μIso F _ _).symm ≪≫
      (f 0 ⊗ᵢ orderedMapIso F fun i => f i.succ)

/-- If the objects in the rows come from one region, the morphisms between their products do. -/
theorem nonempty_linearEquiv_rows {d : SphereDrawing P E} {r : ι} (hr : r ∈ d.regions)
    (hr' : d.regions = {r}) {n : Bool → ℕ} (hn : ∀ b, (d.marks b).length = n b)
    (X : ∀ b, Fin (n b) → C r)
    (hX : ∀ b i, Nonempty ((regionFunctor E d.regions hr).obj (X b (i.cast (hn b))) ≅ d.obj b i)) :
    Nonempty ((orderedTensor (X false) ⟶ orderedTensor (X true)) ≃ₗ[k]
      (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))) := by
  have key {m n : ℕ} (h : m = n) (Y : Fin m → (regionProduct E d.regions).carrier) (Z : Fin n → C r)
      (hY : ∀ i, Nonempty ((regionFunctor E d.regions hr).obj (Z (i.cast h)) ≅ Y i)) :
      Nonempty ((regionFunctor E d.regions hr).obj (orderedTensor Z) ≅ orderedTensor Y) := by
    subst h
    exact ⟨orderedMapIso _ fun i => (hY i).some⟩
  obtain ⟨e⟩ := key (hn false) (d.obj false) (X false) (hX false)
  obtain ⟨e'⟩ := key (hn true) (d.obj true) (X true) (hX true)
  exact ⟨(LinearEquiv.ofBijective ((regionFunctor E d.regions hr).mapLinearMap k)
    (bijective_regionFunctor_map hr' hr _ _)).trans (Linear.homCongr k e e')⟩

end FurtherTheory.RTDefect

end
