import Canon.InfinityCat.Colimit
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Thin simplicial sets and finite families of truth values

A simplicial set is *thin* when it is the nerve of a poset of truth values: its vertices carry
truth values, and maps to it are the same as assignments of truth values to vertices that are
monotone along edges.  In a thin simplicial set colimits are disjunctions.

The propositions, ordered by implication and with disjunction as tensor product, form a
symmetric monoidal poset.  Its category of operators has the finite families of propositions as
objects; a morphism from `(p_a)_{a < m}` to `(p'_b)_{b < k}` is a map of pointed finite sets `α`
from `⟨m⟩` to `⟨k⟩` such that `p_a` implies `p'_b` whenever `α a = b`.  The nerve of this
category, with its map to the nerve of pointed finite sets, is a small symmetric monoidal
∞-category that is not a point, used as a target in examples; its underlying ∞-category is
thin.

## Main definitions and results

* `InfinityCat.IsThin Q val adm`: the valuation `val` presents `Q` as the nerve of the poset of
  the truth values that satisfy `adm`.
* `InfinityCat.IsThin.isStronglyInitial_iff`: strongly initial vertices of a thin simplicial
  set are those with the least value.
* `InfinityCat.IsThin.altSlice`: the slice of a thin simplicial set under a diagram is thin.
* `InfinityCat.IsThin.isColimitCocone_iff`: colimit cocones in a thin simplicial set.
* `InfinityCat.PropFam`: the category of finite families of propositions, with the functor
  `PropFam.index` to pointed finite sets and the map `PropFam.proj` of nerves.
* `InfinityCat.PropFam.val`: the truth value of an object of the underlying ∞-category of
  `PropFam.proj`; `PropFam.lift`: the map to it given by a monotone valuation.
* `InfinityCat.PropFam.isThin`, `InfinityCat.PropFam.isColimitCocone_iff`: the underlying
  ∞-category is thin, and its colimits are disjunctions.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A valuation `val` of the vertices of a simplicial set `Q` in truth values *presents `Q` as
the nerve of a poset of truth values*, those satisfying `adm`, when the value of every vertex
satisfies `adm`, the value of the source of an edge implies the value of its target, a map to
`Q` is determined by the values of its vertices, and every assignment of values satisfying
`adm` to the vertices of a simplicial set, monotone along its edges, comes from a map to
`Q`. -/
def IsThin (Q : SSet.{u}) (val : Q _⦋0⦌ → Prop) (adm : Prop → Prop) : Prop :=
  (∀ z, adm (val z)) ∧ (∀ e : Q _⦋1⦌, val (Q.δ 1 e) → val (Q.δ 0 e)) ∧
    (∀ (X : SSet.{u}) (f g : X ⟶ Q),
      (∀ v : X _⦋0⦌, val (f.app _ v) ↔ val (g.app _ v)) → f = g) ∧
      ∀ (X : SSet.{u}) (φ : X _⦋0⦌ → Prop), (∀ v, adm (φ v)) →
        (∀ e : X _⦋1⦌, φ (X.δ 1 e) → φ (X.δ 0 e)) →
          ∃ f : X ⟶ Q, ∀ v, val (f.app _ v) ↔ φ v

/-- The source of an edge of a standard simplex is at most its target. -/
theorem stdSimplex_δ_one_le_δ_zero {n : ℕ} (e : (Δ[n] : SSet.{u}) _⦋1⦌) :
    stdSimplex.obj₀Equiv ((Δ[n] : SSet.{u}).δ 1 e) ≤
      stdSimplex.obj₀Equiv ((Δ[n] : SSet.{u}).δ 0 e) :=
  stdSimplex.monotone_apply e (Fin.zero_le 1)

namespace IsThin

variable {Q : SSet.{u}} {val : Q _⦋0⦌ → Prop} {adm : Prop → Prop}

/-- In a simplicial set presented as the nerve of a poset of truth values, a vertex is strongly
initial exactly when its value implies the value of every vertex. -/
theorem isStronglyInitial_iff (hQ : IsThin Q val adm) (y : Q _⦋0⦌) :
    IsStronglyInitial y ↔ ∀ z : Q _⦋0⦌, val y → val z := by
  obtain ⟨hadm, hmono, hext, hlift⟩ := hQ
  constructor
  · intro hy z
    obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one (X := Q) y z
    obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (hy 0 σ h₀)
    have := hmono e.edge
    rw [e.src_eq, e.tgt_eq, h₀, h₁] at this
    exact this
  · intro hy n σ hσ
    have hmem : ∀ a : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
        a ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ :=
      fun a => by rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]; exact Set.mem_univ a
    obtain ⟨τ, hτ⟩ := hlift Δ[n + 1] (fun a => val (σ.app _ ⟨a, hmem a⟩))
      (fun a => hadm _) (by
      intro e
      obtain _ | n := n
      · have hle := stdSimplex_δ_one_le_δ_zero e
        rcases hle.eq_or_lt with heq | hlt
        · rw [stdSimplex.obj₀Equiv.injective heq]
          exact id
        · have key : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
          obtain ⟨ha, hb⟩ := key _ _ hlt
          have h0 : (⟨(Δ[0 + 1] : SSet.{u}).δ 1 e, hmem _⟩ :
              (∂Δ[0 + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex 0 0 :=
            Subtype.ext (stdSimplex.obj₀Equiv.injective (by rw [ha]; rfl))
          have h1 : (⟨(Δ[0 + 1] : SSet.{u}).δ 0 e, hmem _⟩ :
              (∂Δ[0 + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex 0 1 :=
            Subtype.ext (stdSimplex.obj₀Equiv.injective (by rw [hb]; rfl))
          rw [h0, h1, hσ]
          exact hy _
      · have he : e ∈ (∂Δ[n + 1 + 1] : (Δ[n + 1 + 1] : SSet.{u}).Subcomplex).obj _ := by
          rw [boundary_obj_eq_univ 1 (n + 1 + 1) (by omega)]; exact Set.mem_univ e
        have := hmono (σ.app _ ⟨e, he⟩)
        rw [← δ_naturality_apply σ (n := 0) 1 ⟨e, he⟩,
          ← δ_naturality_apply σ (n := 0) 0 ⟨e, he⟩] at this
        exact this)
    exact ⟨τ, hext _ _ _ fun v => (hτ v.1).trans (by rfl)⟩

end IsThin

/-- A vertex of a cylinder `Y ⊗ Δ[1]` lies over the vertex `0` or over the vertex `1`. -/
theorem cylinder_vertex_cases {Y : SSet.{u}} (w : (Y ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    w = ι₀.app _ w.1 ∨ w = ι₁.app _ w.1 := by
  have key : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases key (stdSimplex.obj₀Equiv w.2) with h | h
  · refine Or.inl (Prod.ext rfl ?_)
    exact stdSimplex.obj₀Equiv.injective (h.trans (by rfl))
  · refine Or.inr (Prod.ext rfl ?_)
    exact stdSimplex.obj₀Equiv.injective (h.trans (by rfl))

namespace altSlice

variable {K C : SSet.{u}} {p : K ⟶ C}

/-- The map to the slice under `p` given by a map `G : (K ⊗ X) ⊗ Δ[1] ⟶ C` and a map
`f : X ⟶ C` such that `G` restricts to `p` on `K` over the vertex `0` and to `f` on `X` over
the vertex `1`. -/
noncomputable def homMk {X : SSet.{u}} (G : (K ⊗ X) ⊗ Δ[1] ⟶ C) (f : X ⟶ C)
    (h₀ : ι₀ ≫ G = fst K X ≫ p) (h₁ : ι₁ ≫ G = snd K X ≫ f) :
    X ⟶ altSlice p where
  app n := ↾fun x =>
    ⟨⟨((K ◁ yonedaEquiv.symm x) ▷ Δ[1]) ≫ G, yonedaEquiv.symm x ≫ f⟩, by
    constructor
    · rw [ι₀_comp_assoc, h₀, whiskerLeft_fst_assoc]
    · rw [ι₁_comp_assoc, h₁, whiskerLeft_snd_assoc]⟩
  naturality n m θ := by
    ext x
    have key : stdSimplex.map θ.unop ≫ yonedaEquiv.symm x = yonedaEquiv.symm (X.map θ x) :=
      yonedaEquiv_symm_naturality_left θ.unop x
    refine obj_ext ?_ ?_
    · change ((K ◁ yonedaEquiv.symm (X.map θ x)) ▷ Δ[1]) ≫ G =
        ((K ◁ stdSimplex.map θ.unop) ▷ Δ[1]) ≫ ((K ◁ yonedaEquiv.symm x) ▷ Δ[1]) ≫ G
      rw [← key, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    · change yonedaEquiv.symm (X.map θ x) ≫ f =
        stdSimplex.map θ.unop ≫ yonedaEquiv.symm x ≫ f
      rw [← key, Category.assoc]

/-- The apex of a vertex of the slice under `p`: the vertex of `C` at which its cocone ends. -/
noncomputable def apex (s : (altSlice p) _⦋0⦌) : C _⦋0⦌ :=
  yonedaEquiv s.1.2

theorem apex_homMk {X : SSet.{u}} (G : (K ⊗ X) ⊗ Δ[1] ⟶ C) (f : X ⟶ C)
    (h₀ : ι₀ ≫ G = fst K X ≫ p) (h₁ : ι₁ ≫ G = snd K X ≫ f) (v : X _⦋0⦌) :
    apex ((homMk G f h₀ h₁).app _ v) = f.app _ v := by
  change yonedaEquiv (yonedaEquiv.symm v ≫ f) = _
  rw [yonedaEquiv_symm_comp, Equiv.apply_symm_apply]

/-- The apex of the vertex of the slice given by a cocone with vertex `x` is `x`. -/
theorem apex_coconeVertex (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (hx : ι₁ ≫ h = const x) :
    apex (coconeVertex h x hx) = x :=
  yonedaEquiv_const x

/-- The apex of a face of an edge of the slice is the face of the edge of `C` that the edge
of the slice gives. -/
theorem apex_δ (e : (altSlice p) _⦋1⦌) (i : Fin 2) :
    apex ((altSlice p).δ i e) = C.δ i (yonedaEquiv e.1.2) :=
  (yonedaEquiv_naturality (SimplexCategory.δ i) e.1.2).symm

end altSlice

namespace IsThin

variable {K C : SSet.{u}} {val : C _⦋0⦌ → Prop}

/-- Two maps from a cylinder to a thin simplicial set agree when their restrictions to the two
ends agree. -/
theorem cylinder_hom_ext {adm : Prop → Prop} (hC : IsThin C val adm) {Y : SSet.{u}}
    {G G' : Y ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ G = ι₀ ≫ G') (h₁ : ι₁ ≫ G = ι₁ ≫ G') :
    G = G' := by
  refine hC.2.2.1 _ _ _ fun w => ?_
  rcases cylinder_vertex_cases w with hw | hw
  · rw [hw]
    exact iff_of_eq (congrArg val (congrArg (fun φ => φ.app _ w.1) h₀))
  · rw [hw]
    exact iff_of_eq (congrArg val (congrArg (fun φ => φ.app _ w.1) h₁))

/-- The value at a vertex of the diagram implies the value of the apex of every cocone. -/
theorem val_imp_val_apex {adm : Prop → Prop} (hC : IsThin C val adm) {p : K ⟶ C}
    (s : (altSlice p) _⦋0⦌) (k : K _⦋0⦌) : val (p.app _ k) → val (altSlice.apex s) := by
  let G : (K ⊗ Δ[0]) ⊗ Δ[1] ⟶ C := s.1.1
  let k' : (K ⊗ Δ[0] : SSet.{u}) _⦋0⦌ := (k, yonedaEquiv (𝟙 Δ[0]))
  have hmono := hC.2.1 (yonedaEquiv (lift (const k') (𝟙 Δ[1]) ≫ G))
  rw [δ_one_component G k', δ_zero_component G k'] at hmono
  have h₀ : ι₀ ≫ G = fst K _ ≫ p := s.2.1
  have h₁ : ι₁ ≫ G = snd K _ ≫ s.1.2 := s.2.2
  rw [h₀, h₁] at hmono
  exact hmono

/-- The slice of a thin simplicial set under a diagram is thin: its vertices are valued by the
value of their apex, and the admissible values are the upper bounds of the diagram. -/
theorem altSlice (hC : IsThin C val fun _ => True) (p : K ⟶ C) :
    IsThin (InfinityCat.altSlice p) (fun s => val (altSlice.apex s))
      (fun r => ∀ k : K _⦋0⦌, val (p.app _ k) → r) := by
  refine ⟨fun s k => hC.val_imp_val_apex s k, fun e => ?_, fun X f g hfg => ?_,
    fun X φ hadm hφ => ?_⟩
  · change val (altSlice.apex _) → val (altSlice.apex _)
    rw [altSlice.apex_δ, altSlice.apex_δ]
    exact hC.2.1 _
  · ext n x
    induction n using Opposite.rec with | _ n => ?_
    have h2 : (f.app _ x).1.2 = (g.app _ x).1.2 := by
      refine hC.2.2.1 _ _ _ fun a => ?_
      have key : ∀ F : X ⟶ InfinityCat.altSlice p, (F.app _ x).1.2.app _ a =
          altSlice.apex (F.app _ (X.map (stdSimplex.objEquiv a).op x)) := by
        intro F
        have hnat : F.app _ (X.map (stdSimplex.objEquiv a).op x) =
            (InfinityCat.altSlice p).map (stdSimplex.objEquiv a).op (F.app _ x) :=
          ConcreteCategory.congr_hom (F.naturality (stdSimplex.objEquiv a).op) x
        rw [hnat]
        change _ = yonedaEquiv (stdSimplex.map (stdSimplex.objEquiv a) ≫ (F.app _ x).1.2)
        rw [yonedaEquiv_comp, yonedaEquiv_map, Equiv.symm_apply_apply]
      rw [key f, key g]
      exact hfg _
    refine altSlice.obj_ext (hC.cylinder_hom_ext ?_ ?_) h2
    · exact (f.app _ x).2.1.trans (g.app _ x).2.1.symm
    · exact (f.app _ x).2.2.trans ((congrArg _ h2).trans (g.app _ x).2.2.symm)
  · obtain ⟨f₀, hf₀⟩ := hC.2.2.2 X φ (fun _ => trivial) hφ
    obtain ⟨G₀, hG₀⟩ := hC.2.2.2 ((K ⊗ X) ⊗ Δ[1])
      (fun w => (stdSimplex.obj₀Equiv w.2 = 0 ∧ val (p.app _ w.1.1)) ∨
        (stdSimplex.obj₀Equiv w.2 = 1 ∧ φ w.1.2)) (fun _ => trivial) (by
      intro E
      have hle := stdSimplex_δ_one_le_δ_zero E.2
      have key : ∀ a b : Fin 2, a ≤ b →
          (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by
        decide
      rintro (⟨ha, hv⟩ | ⟨ha, hv⟩)
      · rcases key _ _ hle with ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨ha', -⟩
        · refine Or.inl ⟨hb, ?_⟩
          have := hC.2.1 (p.app _ E.1.1)
          rw [← δ_naturality_apply, ← δ_naturality_apply] at this
          exact this hv
        · exact Or.inr ⟨hb, hadm _ _ hv⟩
        · exact absurd (ha.symm.trans ha') (by decide)
      · rcases key _ _ hle with ⟨ha', -⟩ | ⟨ha', -⟩ | ⟨-, hb⟩
        · exact absurd (ha.symm.trans ha') (by decide)
        · exact absurd (ha.symm.trans ha') (by decide)
        · exact Or.inr ⟨hb, hφ E.1.2 hv⟩)
    have h₀ : ι₀ ≫ G₀ = fst K X ≫ p := by
      refine hC.2.2.1 _ _ _ fun w => (hG₀ _).trans ?_
      constructor
      · rintro (⟨-, hv⟩ | ⟨h, -⟩)
        · exact hv
        · have h' : (0 : Fin 2) = 1 :=
            (rfl : stdSimplex.obj₀Equiv (ι₀.app (op ⦋0⦌) w).2 = 0).symm.trans h
          exact absurd h' (by decide)
      · exact fun hv => Or.inl ⟨rfl, hv⟩
    have h₁ : ι₁ ≫ G₀ = snd K X ≫ f₀ := by
      refine hC.2.2.1 _ _ _ fun w => (hG₀ _).trans ?_
      constructor
      · rintro (⟨h, -⟩ | ⟨-, hv⟩)
        · have h' : (1 : Fin 2) = 0 :=
            (rfl : stdSimplex.obj₀Equiv (ι₁.app (op ⦋0⦌) w).2 = 1).symm.trans h
          exact absurd h' (by decide)
        · exact (hf₀ _).2 hv
      · exact fun hv => Or.inr ⟨rfl, (hf₀ _).1 hv⟩
    refine ⟨altSlice.homMk G₀ f₀ h₀ h₁, fun v => ?_⟩
    change val (altSlice.apex _) ↔ _
    rw [altSlice.apex_homMk]
    exact hf₀ v

/-- In a thin simplicial set whose vertices take all truth values, a cocone with vertex `x` is
a colimit cocone exactly when the value of `x` is the disjunction of the values of the
diagram: it is implied by each of them, as for every cocone, and implies that one of them
holds. -/
theorem isColimitCocone_iff (hC : IsThin C val fun _ => True) (h : K ⊗ Δ[1] ⟶ C)
    (x : C _⦋0⦌) :
    IsColimitCocone h x ↔
      ι₁ ≫ h = const x ∧ (val x → ∃ k : K _⦋0⦌, val ((ι₀ ≫ h).app _ k)) := by
  constructor
  · rintro ⟨hx, hinit⟩
    refine ⟨hx, fun hv => ?_⟩
    rw [(hC.altSlice _).isStronglyInitial_iff, altSlice.apex_coconeVertex] at hinit
    obtain ⟨f, hf⟩ := (hC.altSlice (ι₀ ≫ h)).2.2.2 Δ[0]
      (fun _ => ∃ k : K _⦋0⦌, val ((ι₀ ≫ h).app _ k)) (fun _ k hk => ⟨k, hk⟩)
      (fun _ => id)
    exact (hf (yonedaEquiv (𝟙 Δ[0]))).1 (hinit _ hv)
  · rintro ⟨hx, hsup⟩
    refine ⟨hx, ((hC.altSlice _).isStronglyInitial_iff _).2 fun z hv => ?_⟩
    rw [altSlice.apex_coconeVertex] at hv
    obtain ⟨k, hk⟩ := hsup hv
    exact hC.val_imp_val_apex z k hk

end IsThin

/-- In the category of pointed finite sets, the map given by an equality of objects sends a
point to the same point. -/
theorem FinPtd.eqToHom_apply {m n : FinPtd.{w}} (h : m = n) (a : Fin m.card) :
    (eqToHom h : m ⟶ n) a = some (Fin.cast (congrArg FinPtd.card h) a) := by
  subst h
  rfl

/-- The finite families of propositions: a natural number `m` and a family of `m`
propositions, lifted to the universe `w`. -/
def PropFam : Type w := ULift.{w} (Σ m : ℕ, Fin m → Prop)

namespace PropFam

/-- The number of members of a family. -/
abbrev card (X : PropFam.{w}) : ℕ := X.down.1

/-- The members of a family. -/
abbrev mem (X : PropFam.{w}) : Fin X.card → Prop := X.down.2

/-- The family with the given members. -/
abbrev of {m : ℕ} (p : Fin m → Prop) : PropFam.{w} := ULift.up ⟨m, p⟩

/-- The category of finite families of propositions.  A morphism from `(p_a)_{a < m}` to
`(p'_b)_{b < k}` is a pointed map `α` from `⟨m⟩` to `⟨k⟩`, stored as a function
`Fin m → Option (Fin k)`, such that `p_a` implies `p'_b` whenever `α a = b`; so the disjunction
of the `p_a` with `α a = b` implies `p'_b`. -/
instance category : Category.{0} PropFam.{w} where
  Hom X Y :=
    {α : Fin X.card → Option (Fin Y.card) // ∀ a b, α a = some b → X.mem a → Y.mem b}
  id X := ⟨some, fun a b h ha => Option.some_injective _ h ▸ ha⟩
  comp f g := ⟨fun a => (f.1 a).bind g.1, fun a c h ha => by
    obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
    exact g.2 b c hc (f.2 a b hb ha)⟩
  id_comp f := Subtype.ext (by funext a; rfl)
  comp_id f := Subtype.ext (by funext a; simp)
  assoc f g h := Subtype.ext (by funext a; simp [Option.bind_assoc])

/-- The functor from finite families of propositions to pointed finite sets that keeps the
number of members of a family and the pointed map of a morphism. -/
def index : PropFam.{w} ⥤ FinPtd.{w} where
  obj X := FinPtd.of X.card
  map f := f.1

/-- The map from the nerve of the category of finite families of propositions to the nerve of
pointed finite sets. -/
def proj : nerve PropFam.{w} ⟶ NFin.{w} :=
  nerveMap index

/-- The functor to pointed finite sets is faithful: a morphism of families is determined by
its pointed map. -/
theorem index_map_injective {X Y : PropFam.{w}} {f g : X ⟶ Y} (h : index.map f = index.map g) :
    f = g :=
  Subtype.ext h

/-- Two chains of families with the same members and the same chain of pointed maps are
equal. -/
theorem composableArrows_ext {m : ℕ} {s t : ComposableArrows PropFam.{w} m}
    (h : s ⋙ index = t ⋙ index) (hobj : ∀ i, s.obj i = t.obj i) : s = t := by
  refine CategoryTheory.Functor.ext hobj fun i j f => index_map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- The disjunction of the members of a family. -/
def any (X : PropFam.{w}) : Prop :=
  ∃ a, X.mem a

/-- The image in pointed finite sets of a simplex of the fibre over `⟨1⟩` is the degenerate
simplex at `⟨1⟩`. -/
theorem comp_index_of_mem_fibre {n : SimplexCategoryᵒᵖ} {s : (nerve PropFam.{w}).obj n}
    (hs : s ∈ (fibre proj.{w} (NFin.pt 1)).obj n) :
    proj.app n s = NFin.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (NFin.pt 1) := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt 1) (proj.app n s)).1 hs
  obtain rfl := Subsingleton.elim f (SimplexCategory.const _ _ 0)
  exact hf.symm

/-- The members of a simplex of the fibre over `⟨1⟩` are families with one member. -/
theorem card_of_mem_fibre {m : ℕ} {s : (nerve PropFam.{w}) _⦋m⦌}
    (hs : s ∈ (fibre proj.{w} (NFin.pt 1)).obj _) (i : Fin (m + 1)) : (s.obj i).card = 1 :=
  congrArg ULift.down (Functor.congr_obj (comp_index_of_mem_fibre hs) i)

/-- A map of pointed finite sets given by an equality of objects sends no point to the base
point; the same holds for the maps of a chain equal to a chain of such maps. -/
theorem _root_.InfinityCat.FinPtd.exists_map_eq_some {J : Type*} [Category J]
    {F G : J ⥤ FinPtd.{w}} (h : F = G) {i j : J} (f : i ⟶ j) (e : G.obj i = G.obj j)
    (hG : G.map f = eqToHom e) (a : Fin (F.obj i).card) : ∃ b, F.map f a = some b := by
  subst h
  exact ⟨_, (congrFun hG a).trans (FinPtd.eqToHom_apply e a)⟩

/-- The maps of a simplex of the fibre over `⟨1⟩` send no point to the base point. -/
theorem exists_map_eq_some_of_mem_fibre {m : ℕ} {s : (nerve PropFam.{w}) _⦋m⦌}
    (hs : s ∈ (fibre proj.{w} (NFin.pt 1)).obj _) {i j : Fin (m + 1)} (f : i ⟶ j)
    (a : Fin (s.obj i).card) : ∃ b, (s.map f).1 a = some b := by
  have key : ∀ (T : ComposableArrows FinPtd.{w} 0) (x y : Fin 1) (g : x ⟶ y),
      T.map g = eqToHom (congrArg T.obj (Subsingleton.elim x y)) := by
    intro T x y g
    obtain rfl : x = y := Subsingleton.elim _ _
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp
  exact FinPtd.exists_map_eq_some (comp_index_of_mem_fibre hs) f _ (key (NFin.pt.{w} 1) _ _
    ((SimplexCategory.toCat.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)).toFunctor.map f)) a

/-- Along a simplex of the fibre over `⟨1⟩` the disjunction of the members of a family implies
that of every later one. -/
theorem any_of_mem_fibre {m : ℕ} {s : (nerve PropFam.{w}) _⦋m⦌}
    (hs : s ∈ (fibre proj.{w} (NFin.pt 1)).obj _) {i j : Fin (m + 1)} (f : i ⟶ j) :
    (s.obj i).any → (s.obj j).any := by
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := exists_map_eq_some_of_mem_fibre hs f a
  exact ⟨b, (s.map f).2 a b hb ha⟩

/-- A family with one member is determined by the disjunction of its members. -/
theorem eq_of_card_eq_one {X Y : PropFam.{w}} (hX : X.card = 1) (hY : Y.card = 1)
    (h : X.any ↔ Y.any) : X = Y := by
  obtain ⟨⟨m, p⟩⟩ := X
  obtain ⟨⟨m', p'⟩⟩ := Y
  obtain rfl : m = 1 := hX
  obtain rfl : m' = 1 := hY
  have : p = p' := by
    funext a
    obtain rfl : a = 0 := Subsingleton.elim _ _
    refine propext ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨b, hb⟩ := h.1 ⟨0, ha⟩
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact hb
    · obtain ⟨b, hb⟩ := h.2 ⟨0, ha⟩
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact hb
  rw [this]

/-- The truth value of an object of the underlying ∞-category of truth values. -/
def val (c : (underlying proj.{w} : SSet.{w}) _⦋0⦌) : Prop :=
  (nerveEquiv c.1).any

/-- The value of the source of an edge of the underlying ∞-category of truth values implies
the value of its target. -/
theorem val_mono (e : (underlying proj.{w} : SSet.{w}) _⦋1⦌) :
    val ((underlying proj.{w} : SSet.{w}).δ 1 e) →
      val ((underlying proj.{w} : SSet.{w}).δ 0 e) :=
  any_of_mem_fibre e.2 (homOfLE (Fin.zero_le 1))

/-- An object of the underlying ∞-category of truth values is determined by its value. -/
theorem vertex_ext {c c' : (underlying proj.{w} : SSet.{w}) _⦋0⦌} (h : val c ↔ val c') :
    c = c' := by
  refine Subtype.ext (composableArrows_ext ?_ fun i => ?_)
  · exact (comp_index_of_mem_fibre c.2).trans (comp_index_of_mem_fibre c'.2).symm
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact eq_of_card_eq_one (card_of_mem_fibre c.2 0) (card_of_mem_fibre c'.2 0) h

/-- A map to the underlying ∞-category of truth values is determined by the values of its
vertices. -/
theorem hom_ext {X : SSet.{w}} {f g : X ⟶ (underlying proj.{w} : SSet.{w})}
    (h : ∀ v : X _⦋0⦌, val (f.app _ v) ↔ val (g.app _ v)) : f = g := by
  ext n x
  induction n using Opposite.rec with | _ n => ?_
  induction n using SimplexCategory.rec with | _ m => ?_
  refine Subtype.ext (composableArrows_ext ?_ fun i => ?_)
  · exact (comp_index_of_mem_fibre (f.app _ x).2).trans
      (comp_index_of_mem_fibre (g.app _ x).2).symm
  · have key : ∀ F : X ⟶ (underlying proj.{w} : SSet.{w}), (F.app _ x).1.obj i =
        (F.app _ (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x)).1.obj 0 := by
      intro F
      have hnat : F.app _ (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x) =
          (underlying proj.{w} : SSet.{w}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op
            (F.app _ x) :=
        ConcreteCategory.congr_hom (F.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) x
      rw [hnat]
      rfl
    exact (key f).trans ((congrArg (fun c : (underlying proj.{w} : SSet.{w}) _⦋0⦌ => c.1.obj 0)
      (vertex_ext (h _))).trans (key g).symm)

section Lift

variable {X : SSet.{w}} (φ : X _⦋0⦌ → Prop)
  (hφ : ∀ e : X _⦋1⦌, φ (X.δ 1 e) → φ (X.δ 0 e))

include hφ in
/-- A valuation of the vertices that is monotone along edges is monotone along the vertices of
every simplex. -/
theorem vertex_mono {n : SimplexCategory} (x : X.obj (op n)) {i j : Fin (n.len + 1)}
    (hij : i ≤ j) : φ (X.map (SimplexCategory.const ⦋0⦌ n i).op x) →
      φ (X.map (SimplexCategory.const ⦋0⦌ n j).op x) := by
  induction n using SimplexCategory.rec with | _ m => ?_
  have h := hφ (X.map (SimplexCategory.mkOfLe i j hij).op x)
  have h1 : X.δ 1 (X.map (SimplexCategory.mkOfLe i j hij).op x) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x := by
    change X.map (SimplexCategory.δ 1).op (X.map (SimplexCategory.mkOfLe i j hij).op x) = _
    rw [← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.eq_const_of_zero (SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe i j hij)]
    rfl
  have h0 : X.δ 0 (X.map (SimplexCategory.mkOfLe i j hij).op x) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x := by
    change X.map (SimplexCategory.δ 0).op (X.map (SimplexCategory.mkOfLe i j hij).op x) = _
    rw [← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.eq_const_of_zero (SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe i j hij)]
    rfl
  rwa [h1, h0] at h

/-- The chain of one-member families given by the values of the vertices of a simplex. -/
def liftApp {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    ComposableArrows PropFam.{w} n.unop.len where
  obj i := of fun _ : Fin 1 => φ (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
  map f := ⟨some, fun _ _ _ ha => vertex_mono φ hφ x (leOfHom f) ha⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map to the nerve of the category of families given by a monotone valuation. -/
def liftNerve : X ⟶ nerve PropFam.{w} where
  app n := ↾fun x => liftApp φ hφ x
  naturality n n' θ := by
    ext x
    refine composableArrows_ext rfl fun i => ?_
    change
      (of fun _ : Fin 1 => φ (X.map (SimplexCategory.const ⦋0⦌ n'.unop i).op (X.map θ x))) =
        of fun _ : Fin 1 =>
          φ (X.map (SimplexCategory.const ⦋0⦌ n.unop (θ.unop.toOrderHom i)).op x)
    rw [← Functor.map_comp_apply]
    rfl

theorem liftNerve_comp_proj : liftNerve φ hφ ≫ proj.{w} = SSet.const (NFin.pt 1) :=
  rfl

/-- The map to the underlying ∞-category of truth values given by a valuation of the vertices
that is monotone along edges. -/
def lift : X ⟶ (underlying proj.{w} : SSet.{w}) :=
  Subcomplex.lift (liftNerve φ hφ)
    (range_le_fibre proj (NFin.pt 1) _ (liftNerve_comp_proj φ hφ))

theorem val_lift_app (v : X _⦋0⦌) : val ((lift φ hφ).app _ v) ↔ φ v := by
  change (∃ _ : Fin 1, φ (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v)) ↔ φ v
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

end Lift

/-- The underlying ∞-category of the symmetric monoidal ∞-category of truth values is thin: it
is the nerve of the poset of all truth values. -/
theorem isThin : IsThin (underlying proj.{w} : SSet.{w}) val fun _ => True :=
  ⟨fun _ => trivial, val_mono, fun _ _ _ h => hom_ext h,
    fun _ φ _ hφ => ⟨lift φ hφ, val_lift_app φ hφ⟩⟩

/-- In the underlying ∞-category of truth values a cocone with vertex `x` is a colimit cocone
exactly when the value of `x` holds only if the value of some vertex of the diagram holds; the
converse implication holds for every cocone.  So colimits are disjunctions. -/
theorem isColimitCocone_iff {K : SSet.{w}} (h : K ⊗ Δ[1] ⟶ (underlying proj.{w} : SSet.{w}))
    (x : (underlying proj.{w} : SSet.{w}) _⦋0⦌) :
    IsColimitCocone h x ↔
      ι₁ ≫ h = const x ∧ (val x → ∃ k : K _⦋0⦌, val ((ι₀ ≫ h).app _ k)) :=
  isThin.isColimitCocone_iff h x

/-- In the underlying ∞-category of truth values a diagram `D` has a colimit cocone with
vertex `x` exactly when the value of `x` is the disjunction of the values of the vertices of
the diagram. -/
theorem exists_isColimitCocone_iff {K : SSet.{w}} (D : K ⟶ (underlying proj.{w} : SSet.{w}))
    (x : (underlying proj.{w} : SSet.{w}) _⦋0⦌) :
    (∃ h : K ⊗ Δ[1] ⟶ (underlying proj.{w} : SSet.{w}),
      ι₀ ≫ h = D ∧ IsColimitCocone h x) ↔
      (val x ↔ ∃ k : K _⦋0⦌, val (D.app _ k)) := by
  constructor
  · rintro ⟨h, rfl, hcol⟩
    obtain ⟨hx, hsup⟩ := (isColimitCocone_iff h x).1 hcol
    refine ⟨hsup, fun ⟨k, hk⟩ => ?_⟩
    have hmono :=
      val_mono (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ h))
    rw [δ_one_component h k, δ_zero_component h k, hx, const_app_vertex] at hmono
    exact hmono hk
  · intro hx
    let h : K ⊗ Δ[1] ⟶ (underlying proj.{w} : SSet.{w}) :=
      lift (fun v => (stdSimplex.obj₀Equiv v.2 = 0 ∧ val (D.app _ v.1)) ∨
        (stdSimplex.obj₀Equiv v.2 = 1 ∧ val x)) (by
        intro E
        have hle := stdSimplex_δ_one_le_δ_zero E.2
        have key : ∀ a b : Fin 2, a ≤ b →
            (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by decide
        rintro (⟨ha, hv⟩ | ⟨ha, hv⟩)
        · rcases key _ _ hle with ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨ha', -⟩
          · refine Or.inl ⟨hb, ?_⟩
            have := val_mono (D.app _ E.1)
            rw [← δ_naturality_apply, ← δ_naturality_apply] at this
            exact this hv
          · exact Or.inr ⟨hb, hx.2 ⟨_, hv⟩⟩
          · exact absurd (ha.symm.trans ha') (by decide)
        · rcases key _ _ hle with ⟨ha', -⟩ | ⟨ha', -⟩ | ⟨-, hb⟩
          · exact absurd (ha.symm.trans ha') (by decide)
          · exact absurd (ha.symm.trans ha') (by decide)
          · exact Or.inr ⟨hb, hv⟩)
    have h₀ : ι₀ ≫ h = D := by
      refine hom_ext fun v => (val_lift_app _ _ _).trans ?_
      constructor
      · rintro (⟨-, hv⟩ | ⟨h', -⟩)
        · exact hv
        · have h'' : (0 : Fin 2) = 1 :=
            (rfl : stdSimplex.obj₀Equiv (ι₀.app (op ⦋0⦌) v).2 = 0).symm.trans h'
          exact absurd h'' (by decide)
      · exact fun hv => Or.inl ⟨rfl, hv⟩
    have h₁ : ι₁ ≫ h = const x := by
      refine hom_ext fun v => (val_lift_app _ _ _).trans ?_
      rw [const_app_vertex]
      constructor
      · rintro (⟨h', -⟩ | ⟨-, hv⟩)
        · have h'' : (1 : Fin 2) = 0 :=
            (rfl : stdSimplex.obj₀Equiv (ι₁.app (op ⦋0⦌) v).2 = 1).symm.trans h'
          exact absurd h'' (by decide)
        · exact hv
      · exact fun hv => Or.inr ⟨rfl, hv⟩
    refine ⟨h, h₀, (isColimitCocone_iff h x).2 ⟨h₁, ?_⟩⟩
    rw [h₀]
    exact hx.1

end PropFam

end InfinityCat
