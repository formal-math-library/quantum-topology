import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionCartesian
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# Restriction of sections as a Cartesian fibration

Let `U` be a part of `K`.  Suppose that a homotopy of sections over `K` can be found from its end
and its restriction to `U`, stably, if some marked edges are to go to coCartesian ones.  Then the
edges of sections that send the marked edges to coCartesian ones are Cartesian for the restriction
to `U`, and the edges over `U` lift to such edges.

## Main results

* `InfinityCat.IsStablyExtendable.isCartesianEdge_restrict`
* `InfinityCat.IsStablyExtendable.exists_lift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MarkedPointed

noncomputable section

namespace InfinityCat

variable {B C S : SSet.{u}} {p : C ⟶ S} {v : B ⟶ S} {U : B.Subcomplex}
  {M : Set ((B ⊗ Δ[1] : SSet.{u}) _⦋1⦌)}

/-- Stably extendable maps extend. -/
theorem IsStablyExtendable.hasMarkedExtensions {M : Set (B _⦋1⦌)}
    (h : IsStablyExtendable p U M v) : HasMarkedExtensions p U M v := by
  refine HasMarkedExtensions.of_inverse (ρ_ (B)).inv (ρ_ B).hom (ρ_ B).inv_hom_id
    (ρ_ B).hom_inv_id ?_ (fun e => ⟨fun he => Or.inl ⟨he, PUnit.unit, rfl⟩, ?_⟩) ?_ (h (𝟙_ SSet) ⊥)
  · ext d x
    refine (Iff.trans (Subcomplex.mem_unionProd_iff U ⊥ _) ?_).symm
    simp
  · rintro (h | h)
    · exact h.1
    · exact absurd h.1 (Set.notMem_empty _)
  · rfl

/-- The retraction of the parameters, on a product. -/
def retractParameters (B : SSet.{u}) (n : ℕ) : (B ⊗ Δ[1]) ⊗ Δ[n + 2] ⟶ B ⊗ Δ[n + 2] :=
  lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ hornRetraction n)

/-- At the time `1` the retraction lies in the horn. -/
theorem hornRetraction_mem_of_face {n : ℕ} {d : SimplexCategoryᵒᵖ} (k : (Δ[n + 2] : SSet.{u}).obj d)
    (s : (Δ[1] : SSet.{u}).obj d)
    (hs : s ∈ (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).obj d) :
    (hornRetraction n).app d (k, s) ∈ Λ[n + 2, Fin.last (n + 2)].obj d := by
  have h : s = (const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1]).app d k :=
    SSet.stdSimplex.ext _ _ fun i => Finset.mem_singleton.1
      ((SSet.stdSimplex.mem_face_iff (d := d.unop.len) {1} s).1 hs i)
  rw [h]
  exact ι₁_hornRetraction_mem n k

/-- **Horns at the last vertex** can be filled, with a given filling over a part. -/
theorem IsStablyExtendable.exists_horn_extension
    (h : IsStablyExtendable p
      (U.unionProd (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex)) M (fst _ _ ≫ v))
    {n : ℕ}
    (φ : (U.unionProd Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ C)
    (hφ : φ ≫ p = (U.unionProd Λ[n + 2, Fin.last (n + 2)]).ι ≫ fst _ _ ≫ v)
    (hM : ∀ e ∈ M, ∀ (k : (Δ[n + 2] : SSet.{u}) _⦋0⦌) hk, IsCoCartesianEdge p (φ.app (op ⦋1⦌)
      ⟨(retractParameters B n).app (op ⦋1⦌) (e, (Δ[n + 2] : SSet.{u}).σ 0 k), hk⟩)) :
    ∃ Φ : B ⊗ Δ[n + 2] ⟶ C, (U.unionProd Λ[n + 2, Fin.last (n + 2)]).ι ≫ Φ = φ ∧
      Φ ≫ p = fst _ _ ≫ v := by
  let A := (U.unionProd (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex)).unionProd
    Λ[n + 2, Fin.last (n + 2)]
  have hr : Subcomplex.range (A.ι ≫ retractParameters B n) ≤
      U.unionProd Λ[n + 2, Fin.last (n + 2)] := by
    rintro d _ ⟨⟨⟨⟨b, s⟩, k⟩, hx⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hx | hx
    · exact Or.inl (hornRetraction_mem n k s hx)
    · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hx | hx
      · exact Or.inl (hornRetraction_mem_of_face k s hx)
      · exact Or.inr hx
  let f : (A : SSet.{u}) ⟶ C := Subcomplex.lift (A.ι ≫ retractParameters B n) hr ≫ φ
  obtain ⟨F, hF, hFp, -⟩ := h _ _ f (by
    rw [Category.assoc, hφ]
    rfl) (by
    rintro ⟨⟨e, k⟩, hx⟩ (⟨he, k, rfl⟩ | ⟨he, -⟩)
    · exact hM e he k _
    · exact absurd he (Set.notMem_empty _))
  let z : B ⊗ Δ[n + 2] ⟶ (B ⊗ Δ[1]) ⊗ Δ[n + 2] := ι₀ ▷ _
  have hz : z ≫ retractParameters B n = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
    exact congrArg (snd B Δ[n + 2] ≫ ·) (ι₀_hornRetraction n)
  refine ⟨z ≫ F, ?_, ?_⟩
  · ext d ⟨x, hx⟩
    have hx' : z.app d x ∈ A.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id
        fun h => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
    refine (congrArg (fun ψ => ψ.app d ⟨z.app d x, hx'⟩) hF).trans ?_
    exact congrArg (φ.app d) (Subtype.ext (congrArg (fun ψ => ψ.app d x) hz))
  · rw [Category.assoc, hFp]
    rfl

end InfinityCat

namespace InfinityCat

open MonoidalClosed (uncurry curry uncurry_curry curry_uncurry uncurry_natural_left
  uncurry_natural_right uncurry_injective)

variable {K V S : SSet.{u}} {q : V ⟶ S} {v : K ⟶ S} {U : K.Subcomplex}
  {P : Set (((ihom K).obj V) _⦋0⦌)} {Q : Set (((ihom (U : SSet.{u})).obj V) _⦋0⦌)}
  {M : Set ((K ⊗ Δ[1] : SSet.{u}) _⦋1⦌)}

/-- The map of two variables of an edge of sections. -/
def sectionHomotopy (e : (fullSections q v P : SSet.{u}) _⦋1⦌) : K ⊗ Δ[1] ⟶ V :=
  uncurry (SSet.yonedaEquiv.symm e ≫ (fullSections q v P).ι)

/-- An edge of sections that sends marked edges to coCartesian ones. -/
def IsMarkedHomotopy (M : Set ((K ⊗ Δ[1] : SSet.{u}) _⦋1⦌))
    (e : (fullSections q v P : SSet.{u}) _⦋1⦌) : Prop :=
  ∀ x ∈ M, IsCoCartesianEdge q ((sectionHomotopy e).app _ x)

/-- At each vertex the retraction of the horn gives the last edge or a degenerate one. -/
theorem hornPush_eq (n : ℕ) (k : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋0⦌) :
    SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ hornPush n) =
        horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
          (Fin.le_last _) (by
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
            exact Finset.card_le_two.trans (by omega)) ∨
      SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ hornPush n) =
        (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).σ 0 k := by
  by_cases hk : k.1 0 = (Fin.last (n + 1)).castSucc
  · refine Or.inl (Subtype.ext (SSet.stdSimplex.ext _ _ fun i ↦ ?_))
    fin_cases i
    · change pushLast n 0 (k.1 0) = (Fin.last (n + 1)).castSucc
      rw [pushLast, if_neg fun h ↦ absurd h.1 (by decide)]
      exact hk
    · change pushLast n 1 (k.1 0) = Fin.last (n + 2)
      rw [pushLast, if_pos ⟨rfl, hk⟩]
  · refine Or.inr (Subtype.ext (SSet.stdSimplex.ext _ _ fun i ↦ ?_))
    fin_cases i
    · change pushLast n 0 (k.1 0) = k.1 0
      rw [pushLast, if_neg fun h ↦ hk h.2]
    · change pushLast n 1 (k.1 0) = k.1 0
      rw [pushLast, if_neg fun h ↦ hk h.2]

variable (hPQ : ∀ s ∈ P, (sections q v).obj (op ⦋0⦌) s →
    ((MonoidalClosed.pre U.ι).app V).app _ s ∈ Q)

/-- **Restriction of sections has Cartesian edges**: those that send the marked edges to coCartesian
ones. -/
theorem IsStablyExtendable.isCartesianEdge_restrict
    (h : IsStablyExtendable q
      (U.unionProd (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex)) M (fst _ _ ≫ v))
    (hdeg : ∀ s : (fullSections q v P : SSet.{u}) _⦋0⦌,
      IsMarkedHomotopy M ((fullSections q v P : SSet.{u}).σ 0 s))
    {e : (fullSections q v P : SSet.{u}) _⦋1⦌} (he : IsMarkedHomotopy M e) :
    SSet.IsCartesianEdge (SectionKan.restrict (q := q) U.ι rfl hPQ) e := by
  intro n σ τ hσe sq
  let Hn : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, Fin.last (n + 2)]
  let G : K ⊗ (Hn : SSet.{u}) ⟶ V := uncurry (σ ≫ (fullSections q v P).ι)
  let T : (U : SSet.{u}) ⊗ Δ[n + 2] ⟶ V := uncurry (τ ≫ (fullSections q (U.ι ≫ v) Q).ι)
  have hGT : U.ι ▷ _ ≫ G = (U : SSet.{u}) ◁ Hn.ι ≫ T := by
    refine (SectionKan.uncurry_pre _ _).symm.trans (Eq.trans (congrArg uncurry ?_)
      (uncurry_natural_left _ _))
    rw [Category.assoc, ← SectionKan.restrict_ι (q := q) U.ι rfl hPQ, reassoc_of% sq.w]
  have hGq : G ≫ q = fst _ _ ≫ v :=
    uncurry_sections_comp (σ ≫ Subcomplex.homOfLE inf_le_left)
  have hTq : T ≫ q = fst _ _ ≫ U.ι ≫ v :=
    uncurry_sections_comp (τ ≫ Subcomplex.homOfLE inf_le_left)
  let po := Subcomplex.unionProd.isPushout U Hn
  let φ := po.desc G T hGT
  have hφ : φ ≫ q = (U.unionProd Hn).ι ≫ fst _ _ ≫ v := by
    refine po.hom_ext ?_ ?_
    · rw [po.inl_desc_assoc, hGq]
      rfl
    · rw [po.inr_desc_assoc, hTq]
      rfl
  obtain ⟨Φ, hΦ, hΦq⟩ := h.exists_horn_extension φ hφ (fun x hx k hk => by
    have hk' : k ∈ Hn.obj (op ⦋0⦌) := by
      change k ∈ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj _
      rw [horn_obj_eq_univ _ 0]
      exact Set.mem_univ _
    let k' : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋0⦌ := ⟨k, hk'⟩
    let L : Δ[1] ⟶ (Hn : SSet.{u}) := lift (const k') (𝟙 Δ[1]) ≫ hornPush n
    have hL : IsMarkedHomotopy M (σ.app _ (SSet.yonedaEquiv L)) := by
      rcases hornPush_eq n k' with e' | e'
      · exact (congrArg (fun y => IsMarkedHomotopy M (σ.app _ y)) e').mpr (hσe.symm ▸ he)
      · refine (congrArg (fun y => IsMarkedHomotopy M (σ.app _ y)) e').mpr ?_
        rw [SSet.σ_naturality_apply]
        exact hdeg _
    have e₁ : sectionHomotopy (σ.app _ (SSet.yonedaEquiv L)) = K ◁ L ≫ G := by
      rw [sectionHomotopy, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Category.assoc,
        uncurry_natural_left]
    have e₂ := congrArg (fun ψ => ψ.app (op ⦋1⦌) x) e₁
    refine (congrArg (IsCoCartesianEdge q) ?_).mp (hL x hx)
    have e₃ : (K ◁ L ≫ G).app (op ⦋1⦌) x = G.app _ (x.1, L.app _ x.2) := rfl
    have e₄ := congrArg (fun ψ => ψ.app (op ⦋1⦌) (x.1, L.app _ x.2)) (po.inl_desc G T hGT)
    refine e₂.trans (e₃.trans (e₄.symm.trans
      (congrArg (φ.app _) (Subtype.ext (Prod.ext rfl ?_)))))
    refine congrArg (fun g => (hornRetraction n).app _ ((Δ[n + 2] : SSet.{u}).map g k, x.2)) ?_
    exact Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
  have hΦG : K ◁ Hn.ι ≫ Φ = G :=
    (congrArg (Subcomplex.unionProd.ι₁ U Hn ≫ ·) hΦ).trans (po.inl_desc G T hGT)
  have hΦT : U.ι ▷ _ ≫ Φ = T :=
    (congrArg (Subcomplex.unionProd.ι₂ U Hn ≫ ·) hΦ).trans (po.inr_desc G T hGT)
  obtain ⟨g, hg⟩ := exists_hom_sections Φ hΦq
  have hgσ : Hn.ι ≫ g ≫ (sections q v).ι = σ ≫ (fullSections q v P).ι :=
    uncurry_injective (by rw [uncurry_natural_left, hg, hΦG])
  have hgτ : (g ≫ (sections q v).ι) ≫ (MonoidalClosed.pre U.ι).app V =
      τ ≫ (fullSections q (U.ι ≫ v) Q).ι :=
    uncurry_injective (by rw [SectionKan.uncurry_pre, hg, hΦT])
  have hrange : Subcomplex.range (g ≫ (sections q v).ι) ≤ fullSections q v P := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun k => ?_)
    · rintro d _ ⟨x, rfl⟩
      exact (g.app d x).2
    · have hk : k ∈ Hn.obj (op ⦋0⦌) := by
        change k ∈ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj _
        rw [horn_obj_eq_univ _ 0]
        exact Set.mem_univ _
      have e := congrArg (fun ψ => ψ.app _ (⟨k, hk⟩ : (Hn : SSet.{u}) _⦋0⦌)) hgσ
      exact (congrArg (· ∈ P) e).mpr ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨k, hk⟩).2.2)
  refine ⟨⟨⟨Subcomplex.lift _ hrange, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fullSections q v P).ι, Category.assoc, Subcomplex.lift_ι, hgσ]
  · rw [← cancel_mono (fullSections q (U.ι ≫ v) Q).ι, Category.assoc, SectionKan.restrict_ι,
      Subcomplex.lift_ι_assoc, hgτ]

/-- A map on an interval is constant on the last vertex. -/
theorem face_ι_comp {X : SSet.{u}} (f : Δ[1] ⟶ X) :
    (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ f =
      const (f.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
  refine Eq.trans ?_ (const_comp (SSet.stdSimplex.obj₀Equiv.symm 1) f)
  ext d ⟨s, hs⟩
  refine congrArg (f.app d) ?_
  exact SSet.stdSimplex.ext _ _ fun i => Finset.mem_singleton.1
    ((SSet.stdSimplex.mem_face_iff (d := d.unop.len) {1} s).1 hs i)

/-- The homotopy of an edge of sections lies over the base. -/
theorem sectionHomotopy_comp (e : (fullSections q v P : SSet.{u}) _⦋1⦌) :
    sectionHomotopy e ≫ q = fst _ _ ≫ v :=
  uncurry_sections_comp (SSet.yonedaEquiv.symm e ≫ Subcomplex.homOfLE inf_le_left)

/-- An edge of sections is determined by its homotopy. -/
theorem sectionHomotopy_injective :
    Function.Injective (sectionHomotopy (q := q) (v := v) (P := P)) := fun _ _ h =>
  SSet.yonedaEquiv.symm.injective
    ((cancel_mono (fullSections q v P).ι).1 (uncurry_injective h))

/-- The homotopy of a restricted edge. -/
theorem sectionHomotopy_restrict (e : (fullSections q v P : SSet.{u}) _⦋1⦌) :
    sectionHomotopy ((SectionKan.restrict (q := q) U.ι rfl hPQ).app _ e) =
      U.ι ▷ _ ≫ sectionHomotopy e := by
  rw [sectionHomotopy, ← SSet.yonedaEquiv_symm_comp, Category.assoc, SectionKan.restrict_ι,
    ← Category.assoc, SectionKan.uncurry_pre, sectionHomotopy]

/-- At the last vertex the homotopy is the target of the edge. -/
theorem face_sectionHomotopy {e e' : (fullSections q v P : SSet.{u}) _⦋1⦌}
    (h : (fullSections q v P : SSet.{u}).δ 0 e = (fullSections q v P : SSet.{u}).δ 0 e') :
    K ◁ (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ sectionHomotopy e =
      K ◁ (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ sectionHomotopy e' := by
  rw [sectionHomotopy, sectionHomotopy, ← uncurry_natural_left, ← uncurry_natural_left,
    ← Category.assoc, ← Category.assoc, face_ι_comp, face_ι_comp, yonedaEquiv_symm_app_one,
    yonedaEquiv_symm_app_one, h]

/-- **Edges of sections lift** along restriction, with any given target. -/
theorem IsStablyExtendable.exists_lift
    (h : IsStablyExtendable q
      (U.unionProd (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex)) M (fst _ _ ≫ v))
    (hdeg : ∀ s : (fullSections q v P : SSet.{u}) _⦋0⦌,
      IsMarkedHomotopy M ((fullSections q v P : SSet.{u}).σ 0 s))
    (y : (fullSections q v P : SSet.{u}) _⦋0⦌)
    (f : (fullSections q (U.ι ≫ v) Q : SSet.{u}) _⦋1⦌)
    (hf : (fullSections q (U.ι ≫ v) Q : SSet.{u}).δ 0 f =
      (SectionKan.restrict (q := q) U.ι rfl hPQ).app _ y)
    (hfM : ∀ x ∈ M, ∀ hx : x.1 ∈ U.obj _,
      IsCoCartesianEdge q ((sectionHomotopy f).app _ (⟨x.1, hx⟩, x.2)))
    (hP : ∀ F : K ⊗ Δ[1] ⟶ V, F ≫ q = fst _ _ ≫ v →
      (∀ x ∈ M, IsCoCartesianEdge q (F.app _ x)) → U.ι ▷ _ ≫ F = sectionHomotopy f →
        K ◁ (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ F =
            K ◁ (SSet.stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex).ι ≫
              sectionHomotopy ((fullSections q v P : SSet.{u}).σ 0 y) →
          (curry F).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) ∈ P) :
    ∃ e : (fullSections q v P : SSet.{u}) _⦋1⦌, (fullSections q v P : SSet.{u}).δ 0 e = y ∧
      (SectionKan.restrict (q := q) U.ι rfl hPQ).app _ e = f ∧ IsMarkedHomotopy M e := by
  let E : (Δ[1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {1}
  let Y := sectionHomotopy ((fullSections q v P : SSet.{u}).σ 0 y)
  let G : K ⊗ (E : SSet.{u}) ⟶ V := K ◁ E.ι ≫ Y
  let po := Subcomplex.unionProd.isPushout U E
  have hG : U.ι ▷ _ ≫ G = (U : SSet.{u}) ◁ E.ι ≫ sectionHomotopy f := by
    refine Eq.trans (whisker_exchange_assoc U.ι E.ι Y).symm ?_
    rw [← sectionHomotopy_restrict hPQ]
    refine face_sectionHomotopy ?_
    rw [hf, SSet.σ_naturality_apply]
    exact (SSet.δ_comp_σ_self_apply 0 _).symm
  let φ := po.desc G (sectionHomotopy f) hG
  have hφG : Subcomplex.unionProd.ι₁ U E ≫ φ = G := po.inl_desc _ _ _
  have hφf : Subcomplex.unionProd.ι₂ U E ≫ φ = sectionHomotopy f := po.inr_desc _ _ _
  obtain ⟨F, hF, hFq, hFM⟩ := h.hasMarkedExtensions φ (by
    refine po.hom_ext ?_ ?_
    · rw [reassoc_of% hφG, Category.assoc, sectionHomotopy_comp]
      rfl
    · rw [reassoc_of% hφf, sectionHomotopy_comp]
      rfl) (by
    rintro ⟨x, hx⟩ hxM
    rcases (Subcomplex.mem_unionProd_iff U E x).1 hx with hx' | hx'
    · have e := congrArg (fun ψ => ψ.app (op ⦋1⦌) (x.1, ⟨x.2, hx'⟩)) hφG
      exact (congrArg (IsCoCartesianEdge q) e).mpr (hdeg y x hxM)
    · have e := congrArg (fun ψ => ψ.app (op ⦋1⦌) (⟨x.1, hx'⟩, x.2)) hφf
      exact (congrArg (IsCoCartesianEdge q) e).mpr (hfM x hxM hx'))
  have hFG : K ◁ E.ι ≫ F = G := (congrArg (Subcomplex.unionProd.ι₁ U E ≫ ·) hF).trans hφG
  have hFf : U.ι ▷ _ ≫ F = sectionHomotopy f :=
    (congrArg (Subcomplex.unionProd.ι₂ U E ≫ ·) hF).trans hφf
  obtain ⟨g, hg⟩ := exists_hom_sections F hFq
  have hy : (g ≫ (sections q v).ι).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y.1 := by
    have e : E.ι ≫ g ≫ (sections q v).ι = E.ι ≫
        SSet.yonedaEquiv.symm ((fullSections q v P : SSet.{u}).σ 0 y) ≫ (fullSections q v P).ι :=
      uncurry_injective ((uncurry_natural_left E.ι _).trans (Eq.trans
        (congrArg (K ◁ E.ι ≫ ·) hg) (hFG.trans (uncurry_natural_left E.ι _).symm)))
    have e' := congrArg (fun ψ : (E : SSet.{u}) ⟶ _ => ψ.app (op ⦋0⦌)
      ⟨SSet.stdSimplex.obj₀Equiv.symm 1,
        (SSet.stdSimplex.mem_face_iff (d := 0) {1} _).2 fun i => Finset.mem_singleton.2 rfl⟩) e
    refine Eq.trans e' (congrArg Subtype.val (?_ : _ = y))
    exact (yonedaEquiv_symm_app_one _).trans (SSet.δ_comp_σ_self_apply 0 y)
  have hrange : Subcomplex.range (g ≫ (sections q v).ι) ≤ fullSections q v P := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun k => ?_)
    · rintro d _ ⟨x, rfl⟩
      exact (g.app d x).2
    · obtain ⟨k, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
      fin_cases k
      · have e := hP F hFq hFM hFf hFG
        rw [← hg, curry_uncurry] at e
        exact e
      · exact (congrArg (· ∈ P) hy).mpr ((vertex_mem_fullSubcomplex_iff _).1 y.2.2)
  let e := SSet.yonedaEquiv (Subcomplex.lift _ hrange)
  have he : sectionHomotopy e = F := by
    rw [sectionHomotopy, Equiv.symm_apply_apply, Subcomplex.lift_ι, hg]
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    exact Subtype.ext hy
  · refine sectionHomotopy_injective ?_
    rw [sectionHomotopy_restrict, he, hFf]
  · rw [IsMarkedHomotopy, he]
    exact hFM

end InfinityCat
