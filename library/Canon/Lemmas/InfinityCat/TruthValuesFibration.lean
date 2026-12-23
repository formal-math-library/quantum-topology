import Canon.Lemmas.InfinityCat.TruthValues
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# CoCartesian edges of the nerve of finite families of truth values

The map `PropFam.proj` from the nerve of the category of finite families of propositions to the
nerve of pointed finite sets is a coCartesian fibration.  The coCartesian lift of a pointed map
`α` at a family `p` is the morphism to the pushforward of `p` along `α`, whose members are the
disjunctions of the members of `p` over the fibres of `α`; an edge is coCartesian exactly when
its target is the pushforward of its source.

## Main definitions and results

* `InfinityCat.PropFam.push`, `InfinityCat.PropFam.toPush`: the pushforward of a family along a
  pointed map, and the morphism to it.
* `InfinityCat.PropFam.isCoCartesianEdge_iff`: the coCartesian edges are those whose target is
  the pushforward of their source.
* `InfinityCat.PropFam.isCoCartesianFibration_proj`: the map to the nerve of pointed finite
  sets is a coCartesian fibration.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace PropFam

/-- The pushforward of a family `p` of propositions along a pointed map `α` from `⟨m⟩` to
`⟨k⟩`: its member of index `b` is the disjunction of the `p a` with `α a = b`. -/
def push {m k : ℕ} (α : Fin m → Option (Fin k)) (p : Fin m → Prop) : Fin k → Prop :=
  fun b => ∃ a, α a = some b ∧ p a

/-- The morphism from a family of propositions to its pushforward along a pointed map `α`,
with underlying pointed map `α`. -/
def toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (p : Fin m → Prop) :
    (PropFam.of.{w} p) ⟶ PropFam.of (push α p) :=
  ⟨α, fun a _ h ha => ⟨a, h, ha⟩⟩

/-- A morphism `f : X ⟶ Y` of families of propositions whose target is the pushforward of its
source is coCartesian over pointed finite sets in the sense of ordinary category theory. -/
theorem existsUnique_of_forall_mem {X Y : PropFam.{w}} (f : X ⟶ Y)
    (hf : ∀ b, Y.mem b → ∃ a, f.1 a = some b ∧ X.mem a) ⦃Z : PropFam.{w}⦄ (g : X ⟶ Z)
    (u : index.obj Y ⟶ index.obj Z) (hu : index.map f ≫ u = index.map g) :
    ∃! h : Y ⟶ Z, index.map h = u ∧ f ≫ h = g := by
  refine ⟨⟨u, fun b c hbc hb => ?_⟩, ⟨rfl, Subtype.ext hu⟩, ?_⟩
  · obtain ⟨a, hab, ha⟩ := hf b hb
    refine g.2 a c ?_ ha
    have h1 : (f.1 a).bind u = g.1 a := congrFun hu a
    rw [← h1, hab]
    exact hbc
  · rintro h ⟨rfl, -⟩
    rfl

/-- The edge of a morphism of families of propositions whose target is the pushforward of its
source is coCartesian over the nerve of pointed finite sets. -/
theorem isCoCartesianEdge_of_forall_mem {X Y : PropFam.{w}} (f : X ⟶ Y)
    (hf : ∀ b, Y.mem b → ∃ a, f.1 a = some b ∧ X.mem a) :
    IsCoCartesianEdge PropFam.proj.{w} (ComposableArrows.mk₁ f) := by
  intro n σ₀ τ hτ hσ₀
  exact exists_lift_horn_zero_of_isCoCartesian index f (existsUnique_of_forall_mem f hf) n σ₀ τ
    hτ _ hσ₀

/-- The edge of the morphism from a family of propositions to its pushforward is
coCartesian. -/
theorem isCoCartesianEdge_toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (p : Fin m → Prop) :
    IsCoCartesianEdge PropFam.proj.{w} (ComposableArrows.mk₁ (toPush α p)) :=
  isCoCartesianEdge_of_forall_mem _ fun _ hb => hb

/-- The edge of a morphism `f : X ⟶ Y` of families of propositions is coCartesian exactly when
`Y` is the pushforward of `X`: each member of `Y` is the disjunction of the members of `X`
sent to it. -/
theorem isCoCartesianEdge_iff {X Y : PropFam.{w}} (f : X ⟶ Y) :
    IsCoCartesianEdge PropFam.proj (ComposableArrows.mk₁ f) ↔
      ∀ b, Y.mem b ↔ ∃ a, f.1 a = some b ∧ X.mem a := by
  constructor
  · intro he b
    refine ⟨fun hb => ?_, fun ⟨a, hab, ha⟩ => f.2 a b hab ha⟩
    obtain ⟨h, hh, -⟩ := exists_comp_eq_of_exists_two_simplex index f he.exists_two_simplex
      (toPush f.1 X.mem) (𝟙 _) (Category.comp_id _)
    exact h.2 b b (congrFun hh b) hb
  · intro h
    exact isCoCartesianEdge_of_forall_mem f fun b hb => (h b).1 hb

/-- The map from the nerve of finite families of propositions to the nerve of pointed finite
sets is a coCartesian fibration: an edge `α` out of the image of a family lifts to the morphism
to the pushforward along `α`. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration PropFam.proj.{w} := by
  refine ⟨innerFibration_nerveMap index, fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = index.obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  refine ⟨ComposableArrows.mk₁ (toPush α X.mem : X ⟶ _), ComposableArrows.ext₀ rfl, ?_,
    isCoCartesianEdge_toPush _ _⟩
  exact nerveMap_app_mk₁ index (toPush α X.mem)

/-! ### Functors associated to the edges of the nerve of pointed finite sets -/

/-- A vertex of the fibre over `{*, 1, …, m}` is a family of `m` propositions. -/
theorem exists_nerveEquiv_eq_of {m : ℕ} (x : (fibre proj.{w} (NFin.pt m) : SSet.{w}) _⦋0⦌) :
    ∃ q : Fin m → Prop, nerveEquiv x.1 = PropFam.of q := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
  have hcard : (nerveEquiv x.1).card = m :=
    (congrArg (fun s : ComposableArrows FinPtd.{w} 0 => (s.obj 0).down) hφ).symm
  generalize nerveEquiv x.1 = X at hcard
  obtain ⟨⟨m', r⟩⟩ := X
  change m' = m at hcard
  subst hcard
  exact ⟨r, rfl⟩

/-- The value of an object of the underlying infinity-category given by a family of one
proposition is that proposition. -/
theorem val_iff_of_nerveEquiv_eq {c : (underlying proj.{w} : SSet.{w}) _⦋0⦌} {q : Fin 1 → Prop}
    (hc : nerveEquiv c.1 = PropFam.of q) : val c ↔ q 0 := by
  change (nerveEquiv c.1).any ↔ q 0
  rw [hc]
  exact ⟨fun ⟨a, ha⟩ => Subsingleton.elim a 0 ▸ ha, fun h => ⟨0, h⟩⟩

/-- The target of a coCartesian edge over a pointed map `α` whose source is the family `q` is
the pushforward of `q` along `α`. -/
theorem δ_zero_eq_of_isCoCartesianEdge {m k : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of k)
    (q : Fin m → Prop) (e : (nerve PropFam.{w}) _⦋1⦌)
    (h1 : nerveEquiv ((nerve PropFam.{w}).δ 1 e) = PropFam.of q)
    (hp : proj.app _ e = ComposableArrows.mk₁ α) (he : IsCoCartesianEdge proj e) :
    nerveEquiv ((nerve PropFam.{w}).δ 0 e) = PropFam.of (push α q) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  change X = PropFam.of q at h1
  subst h1
  change Y = PropFam.of (push α q)
  have hp' : ComposableArrows.mk₁ (index.map f) = ComposableArrows.mk₁ α :=
    (nerveMap_app_mk₁ index f).symm.trans hp
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hp'
  obtain ⟨⟨k', r⟩⟩ := Y
  obtain rfl : k' = k := congrArg ULift.down h₂
  have e1 : eqToHom h₁ = 𝟙 _ := rfl
  have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
  have hf' : index.map f = α := hf.trans ((congrArg₂ (fun a b => a ≫ α ≫ b) e1 e2).trans
    ((Category.id_comp _).trans (Category.comp_id _)))
  have hr := (isCoCartesianEdge_iff f).1 he
  have : r = push α q := by
    funext b
    refine propext ((hr b).trans ?_)
    change (∃ a, (index.map f) a = some b ∧ q a) ↔ _
    rw [hf']
    rfl
  rw [this]

/-- A functor associated to the edge of a pointed map `α` sends a family of propositions to
its pushforward along `α`. -/
theorem nerveEquiv_app_of_isAssociatedFunctor {m k : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of k)
    {F : (fibre proj.{w} (NFin.pt m) : SSet.{w}) ⟶ (fibre proj.{w} (NFin.pt k) : SSet.{w})}
    (hF : IsAssociatedFunctor proj.{w} (nerve.edgeMk α) F)
    (x : (fibre proj.{w} (NFin.pt m) : SSet.{w}) _⦋0⦌) {q : Fin m → Prop}
    (hx : nerveEquiv x.1 = PropFam.of q) :
    nerveEquiv (F.app _ x).1 = PropFam.of (push α q) := by
  obtain ⟨e, h1, h0, hp, he⟩ := hF.exists_isCoCartesianEdge x
  exact (congrArg nerveEquiv h0).symm.trans
    (δ_zero_eq_of_isCoCartesianEdge α q e ((congrArg nerveEquiv h1).trans hx) hp he)

/-- Naturally equivalent maps to the underlying infinity-category of truth values are
equal. -/
theorem eq_of_areNaturallyEquivalent {X : SSet.{w}}
    {f g : X ⟶ (underlying proj.{w} : SSet.{w})} (h : AreNaturallyEquivalent f g) : f = g := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  refine hom_ext fun v => ?_
  obtain ⟨e', -, -, -⟩ := hH v
  have h1 := val_mono
    (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (const v) (𝟙 Δ[1]) ≫ H))
  have h2 := val_mono e'.edge
  rw [e'.src_eq, e'.tgt_eq] at h2
  rw [δ_one_component, δ_zero_component] at h1 h2
  exact ⟨h1, h2⟩

end PropFam

end InfinityCat
