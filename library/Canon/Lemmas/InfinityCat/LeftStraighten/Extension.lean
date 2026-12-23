import Canon.Lemmas.InfinityCat.LeftStraighten.Cylinder
import Canon.Lemmas.InfinityCat.LeftStraighten.ExtensionAlong

/-!
# Extending a left family along a monomorphism

A left family over a simplicial subset with a map to the restriction of a left family that is
bijective over the vertices extends, exactly, to a left family over the whole; maps into the given
family lift to it relative to prescribed lifts over the subset.

## Main results

* `InfinityCat.LeftStraighten.Family.exists_pull_eq_of_total`: a map to the base that restricts
  along a monomorphism to the projection of a family comes from a family with this restriction.
* `InfinityCat.LeftStraighten.Family.exists_extension`: the statement.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace InfinityCat.LeftStraighten.Family

/-- The constant simplex at a vertex. -/
abbrev constSimplex {B : SSet.{u}} (b : B.obj (op ⦋0⦌)) (d : SimplexCategoryᵒᵖ) : B.obj d :=
  B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b

/-- A map of families that is bijective over the constant simplices at a vertex gives unique
lifts of the simplices over that vertex. -/
theorem existsUnique_of_bijective {B' B : SSet.{u}} (i : B' ⟶ B) {e' : Family B'} {G : Family B}
    (θ : Hom e' (G.pull i)) (a : B'.obj (op ⦋0⦌)) {d : SimplexCategoryᵒᵖ}
    (hθ : Function.Bijective (θ.app (constSimplex a d))) (s : G.total.obj d)
    (hs : G.proj.app d s = i.app d (constSimplex a d)) :
    ∃! x : e'.total.obj d, e'.proj.app d x = constSimplex a d ∧
      (θ.totalMap ≫ G.pullMap i).app d x = s := by
  obtain ⟨v, hv⟩ := hθ.2 (G.ofTotal s hs)
  refine ⟨⟨constSimplex a d, v⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact (congrArg (fun w => (⟨i.app d (constSimplex a d), w⟩ : G.total.obj d)) hv).trans
      (G.mk_transport hs s.2)
  · rintro ⟨b, w⟩ ⟨hb, hw⟩
    change b = constSimplex a d at hb
    subst hb
    refine congrArg (Sigma.mk _) (hθ.1 ?_)
    rw [hv]
    have key : ∀ (t : G.total.obj d) (h₁ : t.1 = i.app d (constSimplex a d))
        (u : G.Fibre (i.app d (constSimplex a d))),
        (⟨_, u⟩ : G.total.obj d) = t → u = G.ofTotal t h₁ := by
      rintro _ h₁ u rfl
      exact (G.transport_self _ _).symm
    exact key s hs _ hw

/-- A map to `B` whose part over the image of a monomorphism `i` is the total object of a family
comes, up to an isomorphism, from a family whose restriction along `i` is that family. -/
theorem exists_pull_eq_of_total {B' B E' : SSet.{u}} (i : B' ⟶ B) [Mono i] (e' : Family B')
    (π : E' ⟶ B) (j : e'.total ⟶ E') (hjπ : j ≫ π = e'.proj ≫ i)
    (hjinj : ∀ d, Function.Injective (j.app d))
    (hjsurj : ∀ {d} (t : E'.obj d) (a : B'.obj d), π.app d t = i.app d a →
      ∃ x, e'.proj.app d x = a ∧ j.app d x = t) :
    ∃ (e : Family B) (h : e.pull i = e') (_ : Iso e (ofMap π)) (F : E' ⟶ e.total),
      IsIso F ∧ F ≫ e.proj = π ∧ j ≫ F = eqToHom (congrArg total h.symm) ≫ e.pullMap i := by
  have hj : ∀ {d} (b : B'.obj d) (v : e'.Fibre b), π.app d (j.app d ⟨b, v⟩) = i.app d b :=
    fun {d} b v => congrArg (fun φ : e'.total ⟶ B => φ.app d ⟨b, v⟩) hjπ
  let φ : Iso e' ((ofMap π).pull i) :=
    { equiv := fun {d} b => Equiv.ofBijective (fun v => ⟨j.app d ⟨b, v⟩, hj b v⟩) ⟨fun v v' h =>
        eq_of_heq (Sigma.mk.inj_iff.1 (hjinj d (congrArg Subtype.val h))).2, fun t => by
        obtain ⟨⟨b₀, v⟩, hb, hv⟩ := hjsurj t.1 b t.2
        change b₀ = b at hb
        subst hb
        exact ⟨v, Subtype.ext hv⟩⟩
      equiv_act := fun {d d' b b'} ψ h v => by
        subst h
        refine Subtype.ext ?_
        exact NatTrans.naturality_apply j ψ (⟨b, v⟩ : e'.total.obj d) }
  obtain ⟨e, he, ψ, hψ⟩ := exists_pull_eq (ofMap π) i e' φ
  refine ⟨e, he, ψ, (ofMapIso π).inv ≫ ψ.symm.totalMap,
    inferInstanceAs (IsIso ((ofMapIso π).inv ≫ ψ.totalIso.inv)), ?_, ?_⟩
  · rw [Category.assoc, Iso.totalMap_proj, ← ofMapIso_hom_comp, Iso.inv_hom_id_assoc]
  subst he
  change ψ.pull i = φ at hψ
  ext d t
  obtain ⟨b, v⟩ := t
  have key : ψ.equiv (i.app d b) v = ⟨j.app d ⟨b, v⟩, hj b v⟩ :=
    congrArg (fun χ : Iso (e.pull i) ((ofMap π).pull i) => χ.equiv b v) hψ
  change ψ.symm.totalMap.app d ((ofMapIso π).inv.app d (j.app d ⟨b, v⟩)) = ⟨i.app d b, v⟩
  have h₁ : (ofMapIso π).inv.app d (j.app d ⟨b, v⟩) =
      (⟨i.app d b, ψ.equiv (i.app d b) v⟩ : (ofMap π).total.obj d) := by
    rw [key]
    refine (ofMap π).total_ext (hj b v) (Subtype.ext ?_)
    exact Functor.map_id_apply E' d _
  rw [h₁]
  exact congrArg (Sigma.mk _) ((ψ.equiv _).symm_apply_apply v)

/-- **Extension of left families along a monomorphism.** -/
theorem exists_extension {B' B : SSet.{u}} (i : B' ⟶ B) [Mono i] {e' : Family B'} (he' : e'.IsLeft)
    {G : Family B} (hG : G.IsLeft) (θ : Hom e' (G.pull i))
    (hθ : ∀ (a : B'.obj (op ⦋0⦌)) (d : SimplexCategoryᵒᵖ),
      Function.Bijective (θ.app (constSimplex a d))) :
    ∃ (e : Family B) (h : e.pull i = e'), e.IsLeft ∧
      ∀ {K L : SSet.{u}} (k : L ⟶ K) [Mono k] (κ : K ⟶ G.total) (l₀ : L ⟶ e'.total),
        l₀ ≫ θ.totalMap ≫ G.pullMap i = k ≫ κ →
          ∃ l : K ⟶ e.total, l ≫ e.proj = κ ≫ G.proj ∧
            k ≫ l = l₀ ≫ eqToHom (congrArg total h.symm) ≫ e.pullMap i := by
  obtain ⟨E', π, j, hπ, hjπ, hjinj, hjsurj, hlift⟩ :=
    SSet.leftFibrations.exists_extension_along he' hG i (θ.totalMap ≫ G.pullMap i)
      (by rw [Category.assoc, pullMap_proj, Hom.totalMap_proj_assoc]) fun a d s hs =>
        existsUnique_of_bijective i θ a (hθ a d) s
          (hs.trans (NatTrans.naturality_apply i _ a).symm)
  obtain ⟨e, he, ψ, F, -, hF, hjF⟩ := exists_pull_eq_of_total i e' π j hjπ hjinj hjsurj
  refine ⟨e, he, (isLeft_ofMap hπ).of_iso ψ, fun {K L} k _ κ l₀ hκ => ?_⟩
  obtain ⟨l, hl, hkl⟩ := hlift k κ l₀ hκ
  exact ⟨l ≫ F, by rw [Category.assoc, hF, hl], by rw [← Category.assoc, hkl, Category.assoc, hjF]⟩

end InfinityCat.LeftStraighten.Family
