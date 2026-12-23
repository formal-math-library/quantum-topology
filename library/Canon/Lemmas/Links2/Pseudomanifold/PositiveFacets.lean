import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Published2.Pseudomanifold.Oriented
import Canon.Published2.SimplicialComplex.Generated

/-!
# Closed oriented pseudomanifolds as families of ordered simplices

A closed oriented pseudomanifold of dimension at least two is the same as the family of the lists of
vertices of its facets that are positive. Such a family is finite, it is closed under even and never
under odd permutations, and a ridge of one of its members, with the orientation that this member
induces, has the opposite orientation from exactly one other member.

* `Published2.Pseudomanifold.exists_closedOriented_iff`: these conditions characterise the families.
* `Published2.Pseudomanifold.isOrderedFace_single`: the lists of the vertices of a facet.
-/

namespace Published2.Pseudomanifold

open Geometry.SimplicialComplex PureComplex

variable {V : Type*} [DecidableEq V]

/-- A list of basis vectors lists a simplex of the realisation of `K` exactly when the list of their
indices has no repetition and is a face of `K`. -/
theorem isOrderedFace_single {K : PreAbstractSimplicialComplex V} {m : ℕ}
    (v : Fin (m + 1) → V) : K.realization.IsOrderedFace (fun i => Finsupp.single (v i) (1 : ℝ)) ↔
      Function.Injective v ∧ Finset.univ.image v ∈ K.faces := by
  have himage : Finset.univ.image (fun i => Finsupp.single (v i) (1 : ℝ)) =
      (Finset.univ.image v).image fun x => Finsupp.single x (1 : ℝ) := by
    rw [Finset.image_image]
    rfl
  rw [IsOrderedFace, himage, image_single_mem_faces_onFinsupp]
  exact and_congr_left fun _ =>
    ⟨fun h => h.of_comp (f := fun x => Finsupp.single x (1 : ℝ)), fun h =>
      single_one_injective.comp h⟩

private theorem image_cons {m : ℕ} (a : V) (g : Fin m → V) :
    Finset.univ.image (Fin.cons a g : Fin (m + 1) → V) = insert a (Finset.univ.image g) := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

omit [DecidableEq V] in
private theorem single_cons {m : ℕ} (a : V) (g : Fin m → V) :
    (fun i => Finsupp.single ((Fin.cons a g : Fin (m + 1) → V) i) (1 : ℝ)) =
      Fin.cons (Finsupp.single a 1) fun i => Finsupp.single (g i) 1 := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

/-- The sign of a list of vertices in an oriented pseudomanifold. -/
private noncomputable def facetSign {m : ℕ} (X : ClosedOriented V m) (v : Fin (m + 1) → V) : ℤ :=
  X.orientation.toFun fun i => Finsupp.single (v i) 1

private theorem face_of_facetSign {m : ℕ} (X : ClosedOriented V m) {v : Fin (m + 1) → V}
    (hv : facetSign X v ≠ 0) : Function.Injective v ∧ Finset.univ.image v ∈ X.complex.faces :=
  (isOrderedFace_single v).1 (by_contra fun h => hv (X.orientation.toFun_eq_zero _ h))

private theorem facetSign_comp_perm {m : ℕ} (X : ClosedOriented V m) (v : Fin (m + 1) → V)
    (π : Equiv.Perm (Fin (m + 1))) :
    facetSign X (v ∘ π) = (Equiv.Perm.sign π : ℤ) * facetSign X v :=
  X.orientation.toFun_comp_perm (fun i => Finsupp.single (v i) 1) π

private theorem facetSign_cons {m : ℕ} (X : ClosedOriented V m) {a b : V} {g : Fin m → V}
    (hab : a ≠ b) (ha : facetSign X (Fin.cons a g) ≠ 0) (hb : facetSign X (Fin.cons b g) ≠ 0)
    (hm : m ≠ 0) :
    facetSign X (Fin.cons a g) = -facetSign X (Fin.cons b g) := by
  have ha' := face_of_facetSign X ha
  have hb' := face_of_facetSign X hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hg : (Finset.univ.image fun i => Finsupp.single (g i) (1 : ℝ)) ∈
      X.complex.realization.faces := by
    have h := (image_single_mem_faces_onFinsupp X.complex (Finset.univ.image g)).2
      ((X.complex.isRelLowerSet_faces ha'.2).2 (image_cons a g ▸ Finset.subset_insert _ _)
        (Finset.univ_nonempty.image g))
    rw [Finset.image_image] at h
    exact h
  have h := X.orientation.opposite (Finsupp.single a 1) (Finsupp.single b 1)
    (fun i => Finsupp.single (g i) 1) (fun h => hab (single_one_injective h)) hg
    (single_cons a g ▸ (isOrderedFace_single _).2 ha')
    (single_cons b g ▸ (isOrderedFace_single _).2 hb')
  rwa [← single_cons, ← single_cons] at h

/-- The properties of the positive lists of a closed oriented pseudomanifold. -/
private theorem positive_of_closedOriented {m : ℕ} (X : ClosedOriented V (m + 1)) :
    {v | facetSign X v = 1}.Finite ∧ (∀ v, facetSign X v = 1 → Function.Injective v) ∧
      (∀ v, facetSign X v = 1 → ∀ π : Equiv.Perm (Fin (m + 2)),
        facetSign X (v ∘ π) = 1 ↔ Equiv.Perm.sign π = 1) ∧
      ∀ (a : V) (g : Fin (m + 1) → V), facetSign X (Fin.cons a g) = 1 →
        ∃! b, facetSign X ((Fin.cons b g : Fin (m + 2) → V) ∘ Equiv.swap 0 1) = 1 := by
  have h1 : ∀ {v}, facetSign X v = 1 → facetSign X v ≠ 0 := fun h => by rw [h]; exact one_ne_zero
  refine ⟨?_, fun v hv => (face_of_facetSign X (h1 hv)).1, fun v hv π => ?_, fun a g hag => ?_⟩
  · have hfin : (⋃ s ∈ X.complex.faces, (s : Set V)).Finite :=
      X.finite.biUnion fun s _ => s.finite_toSet
    refine (Set.Finite.pi' fun _ : Fin (m + 2) => hfin).subset fun v hv i => ?_
    exact Set.mem_biUnion (face_of_facetSign X (h1 hv)).2
      (Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ i)))
  · rw [facetSign_comp_perm, hv, mul_one, Units.val_eq_one]
  · obtain ⟨hinj, hface⟩ := face_of_facetSign X (h1 hag)
    have hg : Function.Injective g := (Fin.cons_injective_iff.1 hinj).2
    have har : a ∉ Finset.univ.image g := fun h =>
      (Fin.cons_injective_iff.1 hinj).1 (by simpa using h)
    rw [image_cons] at hface
    have hcard : (Finset.univ.image g).card = m + 1 := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
    have hs : insert a (Finset.univ.image g) ∈
        {s ∈ facets X.complex (m + 1) | Finset.univ.image g ⊆ s} :=
      ⟨⟨hface, by rw [Finset.card_insert_of_notMem har, hcard]⟩, Finset.subset_insert _ _⟩
    have h2 := X.isPseudomanifold.ncard_facets _ ⟨⟨_, hs⟩, hcard⟩
    have hneg : ∀ b, facetSign X ((Fin.cons b g : Fin (m + 2) → V) ∘ Equiv.swap 0 1) = 1 ↔
        facetSign X (Fin.cons b g) = -1 := fun b => by
      rw [facetSign_comp_perm, Equiv.Perm.sign_swap (by simp)]
      simp only [Units.val_neg, Units.val_one, neg_one_mul]
      omega
    have hfacet : ∀ b, facetSign X (Fin.cons b g) = -1 → insert b (Finset.univ.image g) ∈
        {s ∈ facets X.complex (m + 1) | Finset.univ.image g ⊆ s} := fun b hb => by
      obtain ⟨hinj', hface'⟩ := face_of_facetSign X (v := Fin.cons b g) (by rw [hb]; decide)
      rw [image_cons] at hface'
      refine ⟨⟨hface', ?_⟩, Finset.subset_insert _ _⟩
      rw [Finset.card_insert_of_notMem fun h =>
        (Fin.cons_injective_iff.1 hinj').1 (by simpa using h), hcard]
    obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.1 h2
    obtain ⟨t, ht, hts, huniq⟩ : ∃ t ∈ {s ∈ facets X.complex (m + 1) | Finset.univ.image g ⊆ s},
        t ≠ insert a (Finset.univ.image g) ∧ ∀ u ∈ {s ∈ facets X.complex (m + 1) |
          Finset.univ.image g ⊆ s}, u ≠ insert a (Finset.univ.image g) → u = t := by
      rw [hset] at hs ⊢
      rcases hs with hs | hs
      · exact ⟨y, Or.inr rfl, hs ▸ hxy.symm, fun u hu hne =>
          hu.resolve_left fun h => hne (h.trans hs.symm)⟩
      · exact ⟨x, Or.inl rfl, hs ▸ hxy, fun u hu hne =>
          hu.resolve_right fun h => hne (h.trans hs.symm)⟩
    obtain ⟨b, hb, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨ht.2, by rw [hcard, ht.1.2]⟩
    have hba : b ≠ a := fun h => hts (h ▸ rfl)
    have hinsert : ∀ {x y : V}, x ∉ Finset.univ.image g → y ∉ Finset.univ.image g →
        insert x (Finset.univ.image g) = insert y (Finset.univ.image g) → x = y :=
      fun hx _ h => ((Finset.mem_insert.1 (h ▸ Finset.mem_insert_self _ _)).resolve_right hx)
    have hsb : facetSign X (Fin.cons b g) ≠ 0 := by
      have h : Function.Injective (Fin.cons b g : Fin (m + 2) → V) :=
        Fin.cons_injective_iff.2 ⟨fun h => hb (by simpa using h), hg⟩
      rcases X.orientation.toFun_eq_one_or _ ((isOrderedFace_single _).2
        ⟨h, (image_cons b g).symm ▸ ht.1.1⟩) with h | h
      · exact h.trans_ne one_ne_zero
      · exact h.trans_ne (by decide)
    refine ⟨b, (hneg b).2 ?_, fun b' hb' => ?_⟩
    · rw [facetSign_cons X hba hsb (h1 hag) m.succ_ne_zero, hag]
    · have hb' := (hneg b').1 hb'
      have hba' : b' ≠ a := fun h => by
        rw [h, hag] at hb'
        exact absurd hb' (by decide)
      have hb'r : b' ∉ Finset.univ.image g := fun h =>
        (Fin.cons_injective_iff.1
          (face_of_facetSign X (v := Fin.cons b' g) (by rw [hb']; decide)).1).1 (by simpa using h)
      exact hinsert hb'r hb (huniq _ (hfacet b' hb') fun h => hba' (hinsert hb'r har h))

/-- Two lists without repetition of one set differ by a permutation. -/
private theorem exists_perm {m : ℕ} {v w : Fin m → V} (hv : Function.Injective v)
    (hw : Function.Injective w) (h : Finset.univ.image v = Finset.univ.image w) :
    ∃ π : Equiv.Perm (Fin m), v = w ∘ π := by
  have hr : Set.range v = Set.range w := by
    have := congrArg (fun s : Finset V => (s : Set V)) h
    simpa using this
  let π := (Equiv.ofInjective v hv).trans ((Equiv.setCongr hr).trans (Equiv.ofInjective w hw).symm)
  exact ⟨π, funext fun i => (Equiv.apply_ofInjective_symm hw
    (Equiv.setCongr hr (Equiv.ofInjective v hv i))).symm⟩

variable {n : ℕ} {P : Set (Fin (n + 3) → V)}
  (hinj : ∀ v ∈ P, Function.Injective v)
  (hperm : ∀ v ∈ P, ∀ π : Equiv.Perm (Fin (n + 3)), v ∘ π ∈ P ↔ Equiv.Perm.sign π = 1)
  (huniq : ∀ (a : V) (g : Fin (n + 2) → V), Fin.cons a g ∈ P →
    ∃! b, (Fin.cons b g : Fin (n + 3) → V) ∘ Equiv.swap 0 1 ∈ P)

include hperm in
omit [DecidableEq V] in
private theorem comp_mem_iff (v : Fin (n + 3) → V) {π ρ : Equiv.Perm (Fin (n + 3))}
    (h : Equiv.Perm.sign π = Equiv.Perm.sign ρ) : v ∘ π ∈ P ↔ v ∘ ρ ∈ P := by
  have key : ∀ {π ρ : Equiv.Perm (Fin (n + 3))}, Equiv.Perm.sign π = Equiv.Perm.sign ρ →
      v ∘ π ∈ P → v ∘ ρ ∈ P := fun {π ρ} h hπ => by
    have := (hperm _ hπ (π⁻¹ * ρ)).2 (by simp [h])
    rwa [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel_left] at this
  exact ⟨key h, key h.symm⟩

omit [DecidableEq V] in
private theorem cons_comp {m : ℕ} (x : V) (g : Fin m → V) (π : Equiv.Perm (Fin m)) :
    (Fin.cons x (g ∘ π) : Fin (m + 1) → V) =
      Fin.cons x g ∘ Equiv.Perm.decomposeFin.symm (0, π) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

include hperm in
omit [DecidableEq V] in
private theorem swap_mem_iff (x : V) (g : Fin (n + 2) → V) :
    (Fin.cons x g : Fin (n + 3) → V) ∘ Equiv.swap 0 1 ∈ P ↔
      (Fin.cons x (g ∘ Equiv.swap 0 1) : Fin (n + 3) → V) ∈ P := by
  rw [cons_comp]
  refine comp_mem_iff hperm _ ?_
  rw [Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul, Equiv.Perm.sign_swap (by simp),
    Equiv.Perm.sign_swap (by simp)]

include hperm huniq in
omit [DecidableEq V] in
/-- Two facets that induce the same orientation on a common ridge are equal. -/
private theorem eq_of_cons_mem {a b : V} {g : Fin (n + 2) → V}
    (ha : (Fin.cons a g : Fin (n + 3) → V) ∈ P) (hb : (Fin.cons b g : Fin (n + 3) → V) ∈ P) :
    a = b := by
  obtain ⟨c, hc, -⟩ := huniq a g ha
  have h := huniq c _ ((swap_mem_iff hperm c g).1 hc)
  have hg : (g ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = g := by
    funext i
    simp
  exact h.unique ((swap_mem_iff hperm a _).2 (by rwa [hg]))
    ((swap_mem_iff hperm b _).2 (by rwa [hg]))

include hinj hperm in
/-- A list of the vertices of a facet is positive or negative. -/
private theorem mem_or_mem {v w : Fin (n + 3) → V} (hw : w ∈ P) (hv : Function.Injective v)
    (h : Finset.univ.image v = Finset.univ.image w) : v ∈ P ∨ v ∘ Equiv.swap 0 1 ∈ P := by
  obtain ⟨π, rfl⟩ := exists_perm hv (hinj w hw) h
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ
  · exact Or.inl ((hperm w hw π).2 hπ)
  · have h := (hperm w hw (π * Equiv.swap 0 1)).2 (by
      rw [Equiv.Perm.sign_mul, hπ, Equiv.Perm.sign_swap (by simp)]
      rfl)
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc] at h
    exact Or.inr h

/-- The complex spanned by the members of `P`. -/
private abbrev cycleComplex (P : Set (Fin (n + 3) → V)) : PreAbstractSimplicialComplex V :=
  SimplicialComplex.generatedBy {s | ∃ v ∈ P, Finset.univ.image v = s}

include hinj in
private theorem exists_of_mem_facets {s : Finset V} (hs : s ∈ facets (cycleComplex P) (n + 2)) :
    ∃ v ∈ P, Finset.univ.image v = s := by
  obtain ⟨⟨-, -, ⟨v, hv, rfl⟩, hsv⟩, hcard⟩ := hs
  refine ⟨v, hv, (Finset.eq_of_subset_of_card_le hsv ?_).symm⟩
  rw [hcard, Finset.card_image_of_injective _ (hinj v hv), Finset.card_fin]

include hinj in
private theorem image_mem_facets {v : Fin (n + 3) → V} (hv : v ∈ P) :
    Finset.univ.image v ∈ facets (cycleComplex P) (n + 2) :=
  ⟨⟨Finset.univ_nonempty.image v, _, ⟨v, hv, rfl⟩, Finset.Subset.refl _⟩, by
    rw [Finset.card_image_of_injective _ (hinj v hv), Finset.card_fin]⟩

include hinj hperm huniq in
private theorem isPseudomanifold_cycleComplex (hfin : P.Finite) :
    (cycleComplex P).faces.Finite ∧ IsPseudomanifold (cycleComplex P) (n + 2) := by
  have hfaces : (cycleComplex P).faces.Finite := by
    refine ((hfin.image fun v => Finset.univ.image v).biUnion
      fun s _ => s.powerset.finite_toSet).subset ?_
    rintro s ⟨-, -, ⟨v, hv, rfl⟩, hsv⟩
    exact Set.mem_biUnion (Set.mem_image_of_mem _ hv) (Finset.mem_coe.2 (Finset.mem_powerset.2 hsv))
  refine ⟨hfaces, ?_, fun r hr => ?_⟩
  · rintro s ⟨-, -, ⟨v, hv, rfl⟩, hsv⟩
    exact ⟨_, image_mem_facets hinj hv, hsv⟩
  · obtain ⟨⟨s, hs, hrv⟩, hcard⟩ := hr
    obtain ⟨v, hv, rfl⟩ := exists_of_mem_facets hinj hs
    have hlist : ∃ g : Fin (n + 2) → V, Function.Injective g ∧ Finset.univ.image g = r := by
      refine ⟨fun i => (Finset.equivFinOfCardEq hcard).symm i,
        Subtype.val_injective.comp (Equiv.injective _), ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ Subtype.coe_prop _, fun hx =>
        ⟨Finset.equivFinOfCardEq hcard ⟨x, hx⟩, by simp⟩⟩
    have hcons : ∀ {g : Fin (n + 2) → V}, Function.Injective g → Finset.univ.image g = r →
        ∀ {c : V}, c ∉ r → ∀ {w}, w ∈ P → insert c r = Finset.univ.image w →
          (Fin.cons c g : Fin (n + 3) → V) ∈ P ∨
            (Fin.cons c g : Fin (n + 3) → V) ∘ Equiv.swap 0 1 ∈ P :=
      fun {g} hg hgr {c} hc {w} hw h =>
      mem_or_mem hinj hperm hw
        (Fin.cons_injective_iff.2 ⟨fun h' => hc (hgr ▸ by simpa using h'), hg⟩)
        ((image_cons c g).trans (by rw [hgr, h]))
    obtain ⟨a, ha, hav⟩ := Finset.exists_eq_insert_iff.2 ⟨hrv, by
      rw [hcard, Finset.card_image_of_injective _ (hinj v hv), Finset.card_fin]⟩
    obtain ⟨g, hg, hgr, hag⟩ : ∃ g : Fin (n + 2) → V, Function.Injective g ∧
        Finset.univ.image g = r ∧ (Fin.cons a g : Fin (n + 3) → V) ∈ P := by
      obtain ⟨g, hg, hgr⟩ := hlist
      rcases hcons hg hgr ha hv hav with h | h
      · exact ⟨g, hg, hgr, h⟩
      · refine ⟨g ∘ Equiv.swap 0 1, hg.comp (Equiv.injective _), ?_, (swap_mem_iff hperm a g).1 h⟩
        rw [← hgr, ← Finset.image_image, Finset.image_univ_equiv]
    obtain ⟨b, hb, hbu⟩ := huniq a g hag
    have hbP := hb
    rw [swap_mem_iff hperm] at hbP
    have hbr : b ∉ r := fun h => (Fin.cons_injective_iff.1 (hinj _ hbP)).1 (by
      rw [← hgr] at h
      simpa using h)
    have hab : a ≠ b := by
      rintro rfl
      have h := (hperm _ hag (Equiv.swap 0 1)).1 hb
      rw [Equiv.Perm.sign_swap (by simp)] at h
      exact absurd h (by decide)
    have hinsert : insert a r ≠ insert b r := fun h =>
      hab ((Finset.mem_insert.1 (h ▸ Finset.mem_insert_self a r)).resolve_right ha)
    refine Set.ncard_eq_two.2 ⟨_, _, hinsert, Set.ext fun s => ⟨fun hs => ?_, ?_⟩⟩
    · obtain ⟨w, hw, rfl⟩ := exists_of_mem_facets hinj hs.1
      obtain ⟨c, hc, hcw⟩ := Finset.exists_eq_insert_iff.2 ⟨hs.2, by rw [hcard, hs.1.2]⟩
      rw [← hcw]
      rcases hcons hg hgr hc hw hcw with h | h
      · exact Or.inl (eq_of_cons_mem hperm huniq h hag ▸ rfl)
      · exact Or.inr (hbu c h ▸ rfl)
    · have key : ∀ {c}, (Fin.cons c g : Fin (n + 3) → V) ∈ P ∨
          (Fin.cons c (g ∘ Equiv.swap 0 1) : Fin (n + 3) → V) ∈ P →
          insert c r ∈ {s ∈ facets (cycleComplex P) (n + 2) | r ⊆ s} := by
        rintro c (h | h)
        · refine ⟨?_, Finset.subset_insert _ _⟩
          have := image_mem_facets hinj h
          rwa [image_cons, hgr] at this
        · refine ⟨?_, Finset.subset_insert _ _⟩
          have := image_mem_facets hinj h
          rwa [image_cons, ← Finset.image_image, Finset.image_univ_equiv, hgr] at this
      rintro (rfl | rfl)
      · exact key (Or.inl hag)
      · exact key (Or.inr hbP)

open Classical in
/-- The sign of a list of vertices. -/
private noncomputable def listSign (P : Set (Fin (n + 3) → V)) (v : Fin (n + 3) → V) : ℤ :=
  if v ∈ P then 1 else if v ∘ Equiv.swap 0 1 ∈ P then -1 else 0

include hperm in
omit [DecidableEq V] in
private theorem listSign_comp_perm (v : Fin (n + 3) → V) (π : Equiv.Perm (Fin (n + 3))) :
    listSign P (v ∘ π) = (Equiv.Perm.sign π : ℤ) * listSign P v := by
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 3)) 1) = -1 := Equiv.Perm.sign_swap (by simp)
  have hv : v ∈ P → v ∘ Equiv.swap 0 1 ∉ P := fun h h' => by
    have := (hperm v h _).1 h'
    rw [hs] at this
    exact absurd this (by decide)
  have h₁ : v ∘ (1 : Equiv.Perm (Fin (n + 3))) = v := rfl
  have h₂ : (v ∘ π) ∘ Equiv.swap 0 1 =
      v ∘ (π * Equiv.swap 0 1 : Equiv.Perm (Fin (n + 3))) := rfl
  unfold listSign
  rw [h₂]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ
  · rw [comp_mem_iff hperm v (π := π) (ρ := 1) (by simp [hπ]), h₁,
      comp_mem_iff hperm v (π := π * Equiv.swap 0 1) (ρ := Equiv.swap 0 1) (by simp [hπ]), hπ]
    simp
  · rw [comp_mem_iff hperm v (π := π) (ρ := Equiv.swap 0 1) (by rw [hπ, hs]),
      comp_mem_iff hperm v (π := π * Equiv.swap 0 1) (ρ := 1) (by simp [hπ]), h₁, hπ]
    split_ifs with h h' <;> first | exact absurd h (hv h') | simp

open Classical in
/-- The sign of a list of basis vectors. -/
private noncomputable def vectorSign (P : Set (Fin (n + 3) → V)) (f : Fin (n + 3) → V →₀ ℝ) : ℤ :=
  if h : ∃ v : Fin (n + 3) → V, f = fun i => Finsupp.single (v i) 1 then listSign P h.choose else 0

omit [DecidableEq V] in
private theorem vectorSign_single (v : Fin (n + 3) → V) :
    vectorSign P (fun i => Finsupp.single (v i) 1) = listSign P v := by
  have h : ∃ w : Fin (n + 3) → V, (fun i => Finsupp.single (v i) (1 : ℝ)) =
    fun i => Finsupp.single (w i) 1 := ⟨v, rfl⟩
  have h' : h.choose = v := funext fun i => (single_one_injective (congrFun h.choose_spec i)).symm
  rw [vectorSign, dif_pos h, h']

private theorem exists_single {K : PreAbstractSimplicialComplex V} {m : ℕ}
    {f : Fin (m + 1) → V →₀ ℝ} (hf : K.realization.IsOrderedFace f) :
    ∃ v : Fin (m + 1) → V, f = fun i => Finsupp.single (v i) 1 := by
  obtain ⟨u, -, hu⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hf.2
  have h : ∀ i, ∃ x, Finsupp.single x 1 = f i := fun i => by
    have := hu.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 this
    exact ⟨x, hx⟩
  choose v hv using h
  exact ⟨v, funext fun i => (hv i).symm⟩

include hinj hperm in
private theorem listSign_ne_zero_iff (v : Fin (n + 3) → V) : listSign P v ≠ 0 ↔
    Function.Injective v ∧ Finset.univ.image v ∈ (cycleComplex P).faces := by
  constructor
  · intro h
    unfold listSign at h
    split_ifs at h with h1 h2
    · exact ⟨hinj v h1, (image_mem_facets hinj h1).1⟩
    · have h3 := hinj _ h2
      have h4 := (image_mem_facets hinj h2).1
      rw [← Finset.image_image, Finset.image_univ_equiv] at h4
      exact ⟨(Function.Injective.of_comp_iff' v (Equiv.swap 0 1).bijective).1 h3, h4⟩
    · exact absurd rfl h
  · rintro ⟨hv, hf⟩
    obtain ⟨w, hw, h⟩ := exists_of_mem_facets hinj (s := Finset.univ.image v)
      ⟨hf, by rw [Finset.card_image_of_injective _ hv, Finset.card_fin]⟩
    unfold listSign
    rcases mem_or_mem hinj hperm hw hv h.symm with h1 | h1
    · rw [if_pos h1]
      exact one_ne_zero
    · rw [if_pos h1]
      split_ifs <;> decide

include hperm huniq in
omit [DecidableEq V] in
private theorem listSign_cons {a b : V} {g : Fin (n + 2) → V} (hab : a ≠ b)
    (ha : listSign P (Fin.cons a g) ≠ 0) (hb : listSign P (Fin.cons b g) ≠ 0) :
    listSign P (Fin.cons a g) = -listSign P (Fin.cons b g) := by
  have key : ∀ {x : V}, listSign P (Fin.cons x g) ≠ 0 →
      ((Fin.cons x g : Fin (n + 3) → V) ∈ P ∧ listSign P (Fin.cons x g) = 1) ∨
        ((Fin.cons x (g ∘ Equiv.swap 0 1) : Fin (n + 3) → V) ∈ P ∧
          listSign P (Fin.cons x g) = -1) := fun {x} hx => by
    unfold listSign at hx ⊢
    split_ifs at hx ⊢ with h1 h2
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨(swap_mem_iff hperm x g).1 h2, rfl⟩
    · exact absurd rfl hx
  rcases key ha with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases key hb with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩
  · exact absurd (eq_of_cons_mem hperm huniq h h₁) hab
  · rw [h', h₁', neg_neg]
  · rw [h', h₁']
  · exact absurd (eq_of_cons_mem hperm huniq h h₁) hab

/-- The orientation given by the members of `P`. -/
private noncomputable def cycleOrientation :
    (cycleComplex P).realization.Orientation (n + 2) where
  toFun := vectorSign P
  toFun_eq_zero f hf := by
    unfold vectorSign
    split_ifs with h
    · by_contra hne
      refine hf ?_
      rw [h.choose_spec]
      exact (isOrderedFace_single _).2 ((listSign_ne_zero_iff hinj hperm _).1 hne)
    · rfl
  toFun_eq_one_or f hf := by
    obtain ⟨v, rfl⟩ := exists_single hf
    have h := (listSign_ne_zero_iff hinj hperm v).2 ((isOrderedFace_single v).1 hf)
    rw [vectorSign_single]
    unfold listSign at *
    split_ifs at * with h1 h2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl h
  toFun_comp_perm f π := by
    by_cases h : ∃ v : Fin (n + 3) → V, f = fun i => Finsupp.single (v i) 1
    · obtain ⟨v, rfl⟩ := h
      rw [vectorSign_single, ← listSign_comp_perm hperm]
      exact vectorSign_single (v ∘ π)
    · have h' : ¬ ∃ v : Fin (n + 3) → V, f ∘ π = fun i => Finsupp.single (v i) 1 := by
        rintro ⟨v, hv⟩
        refine h ⟨v ∘ π.symm, funext fun i => ?_⟩
        have := congrFun hv (π.symm i)
        simpa using this
      rw [vectorSign, vectorSign, dif_neg h, dif_neg h', mul_zero]
  opposite a b g hab hg ha hb := by
    obtain ⟨v, hv⟩ := exists_single ha
    obtain ⟨w, hw⟩ := exists_single hb
    obtain rfl : g = fun i => Finsupp.single (v i.succ) 1 := funext fun i => congrFun hv i.succ
    obtain rfl : a = Finsupp.single (v 0) 1 := congrFun hv 0
    obtain rfl : b = Finsupp.single (w 0) 1 := congrFun hw 0
    have hne : ∀ x : V, (cycleComplex P).realization.IsOrderedFace
        (Fin.cons (Finsupp.single x (1 : ℝ)) fun i => Finsupp.single (v (Fin.succ i)) 1) →
        listSign P (Fin.cons x fun i => v (Fin.succ i)) ≠ 0 := fun x hx => by
      rw [← single_cons] at hx
      exact (listSign_ne_zero_iff hinj hperm _).2 ((isOrderedFace_single _).1 hx)
    rw [← single_cons, ← single_cons, vectorSign_single, vectorSign_single]
    exact listSign_cons hperm huniq (fun h => hab (h ▸ rfl)) (hne _ ha) (hne _ hb)

omit hinj hperm huniq in
/-- A family `P` of lists of vertices consists of the positive lists of the facets of a closed
oriented pseudomanifold, of dimension at least two, exactly when

* it is finite, and its members have no repetition;
* with a list it contains the even permutations of this list and no odd one;
* when a member consists of `a` and a list `g` of a ridge, there is exactly one vertex `b` for which
  the list of `b` and `g` is negative: one facet induces the opposite orientation on the ridge. -/
theorem exists_closedOriented_iff : (∃ X : ClosedOriented V (n + 2), ∀ v : Fin (n + 3) → V,
      v ∈ P ↔ X.orientation.toFun (fun i => Finsupp.single (v i) 1) = 1) ↔
    P.Finite ∧ (∀ v ∈ P, Function.Injective v) ∧
      (∀ v ∈ P, ∀ π : Equiv.Perm (Fin (n + 3)), v ∘ π ∈ P ↔ Equiv.Perm.sign π = 1) ∧
      ∀ (a : V) (g : Fin (n + 2) → V), Fin.cons a g ∈ P →
        ∃! b, (Fin.cons b g : Fin (n + 3) → V) ∘ Equiv.swap 0 1 ∈ P := by
  constructor
  · rintro ⟨X, hX⟩
    obtain rfl : P = {v | facetSign X v = 1} := Set.ext hX
    exact positive_of_closedOriented X
  · rintro ⟨hfin, hinj, hperm, huniq⟩
    obtain ⟨h, h'⟩ := isPseudomanifold_cycleComplex hinj hperm huniq hfin
    refine ⟨⟨_, h, h', cycleOrientation hinj hperm huniq⟩, fun v => ?_⟩
    change v ∈ P ↔ vectorSign P (fun i => Finsupp.single (v i) 1) = 1
    rw [vectorSign_single, listSign]
    split_ifs with h1 h2 <;> simp [h1]

end Published2.Pseudomanifold
