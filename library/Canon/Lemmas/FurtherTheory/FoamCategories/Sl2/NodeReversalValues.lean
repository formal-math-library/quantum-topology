/-
The foamation with nodes and uprights numbered from the other end.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.NodeReversalWords
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.WordImages

/-!
# The values of the foamation from the other end

The composite of a 2-functor that has the values of the foamation, numbered from the back, with the
symmetry of `U̇_Q(sl_m)` that counts the nodes from the other end has those numbered from the front,
and vice versa.

* `FurtherTheory.NodeReversal.reverse_hasImages`: the values on words and generators.
* `FurtherTheory.NodeReversal.hasFoamationValues`: the theorem.
-/

open CategoryTheory Bicategory PresentedBicategory FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.NodeReversal

variable {m : ℕ}

section Reverse

variable {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
  {lad : List (KacMoody.Letter (Fin (m - 1))) → List (Rung m)} {gen : SlGen m → Cell m}

/-- **Values from one end give values from the other end.** -/
theorem reverse_hasImages (hadd : ∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g),
    Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ) (h : HasImages Φ lad gen) :
    HasImages ((onUdot m).toPseudofunctor.comp Φ) (fun w => lad (w.map letter))
      fun g => (uSign g : ℤ) • gen (uReverseGen g) := by
  obtain ⟨ι, h₁, h₂, h₃⟩ := h
  refine ⟨fun w lam mu hw t => mapEq Φ (map_word w lam mu hw t) ≪≫ ι (w.map letter)
    (lam ∘ Fin.rev) (mu ∘ Fin.rev) ((wordAct_letter w lam).trans (congrArg (· ∘ Fin.rev) hw)) t,
    ?_, ?_, ?_⟩
  · intro lam
    rw [comp_mapId_hom]
    refine (mapEq_unit Φ (map_word [] lam lam rfl 0) ((onUdot m).map_id (UdotSl.obj m lam)) ?_
      (ι [] (lam ∘ Fin.rev) (lam ∘ Fin.rev) rfl 0)).trans (h₁ (lam ∘ Fin.rev))
    rw [map₂_diagram_one fun _ _ => ⟨rfl, rfl⟩]
    exact diagram_comp_eqToHom _ _ _
  · intro w v lam mu nu hw hv s t
    have h₂' : ∀ (u w v : List (KacMoody.Letter (Fin (m - 1)))) (lam mu nu : Fin (m - 1) → ℤ)
        (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu)
        (hv : wordAct (KacMoody.act (slRoot m)) v mu = nu)
        (hu : wordAct (KacMoody.act (slRoot m)) u lam = nu), u = v ++ w →
        (ι u lam nu hu (s + t)).inv ≫ Φ.map₂ (UdotSl.diagram 1 (UdotSl.word u lam nu hu (s + t))
            (UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t)) ≫
          (Φ.mapComp (UdotSl.word w lam mu hw s) (UdotSl.word v mu nu hv t)).hom ≫
            (ι w lam mu hw s).hom ▷ Φ.map (UdotSl.word v mu nu hv t) ≫
              Foam.ladderSum (Φ.obj (UdotSl.obj m lam)) (Φ.obj (UdotSl.obj m mu)) (lad w) s ◁
                (ι v mu nu hv t).hom =
          Foam.matrix 1 (Foam.ladderSum _ _ (lad u) (s + t))
            (Foam.ladderSum _ _ (lad w) s ≫ Foam.ladderSum _ _ (lad v) t) := by
      rintro u w v lam mu nu hw hv hu rfl
      exact h₂ w v lam mu nu hw hv s t
    rw [comp_mapComp_hom]
    refine (mapEq_comp Φ (map_word (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
      (map_word w lam mu hw s) (map_word v mu nu hv t)
      ((onUdot m).map_comp (UdotSl.word w lam mu hw s) (UdotSl.word v mu nu hv t)) ?_ _ _ _).trans
      (h₂' ((v ++ w).map letter) (w.map letter) (v.map letter) (lam ∘ Fin.rev) (mu ∘ Fin.rev)
        (nu ∘ Fin.rev) _ _ _ (List.map_append ..))
    rw [map₂_diagram_one fun _ _ => ⟨rfl, rfl⟩]
    exact diagram_comp_eqToHom _ _ _
  · intro g mu hd hc s t hst
    have h₃' : ∀ (g : SlGen m) (x y : List (KacMoody.Letter (Fin (m - 1))))
        (lam mu : Fin (m - 1) → ℤ) (hd : wordAct (KacMoody.act (slRoot m)) x lam = mu)
        (hc : wordAct (KacMoody.act (slRoot m)) y lam = mu), g.dom KacMoody.leftDom = x →
        g.cod KacMoody.leftCod = y → g.reg KacMoody.leftReg = lam → s - t = uDegree g →
        (ι x lam mu hd s).inv ≫ Φ.map₂ (UdotSl.diagram (FreeAlgebra.ι ℤ ([], g, []))
            (UdotSl.word x lam mu hd s) (UdotSl.word y lam mu hc t)) ≫ (ι y lam mu hc t).hom =
          Foam.matrix (gen g) (Foam.ladderSum _ _ (lad x) s) (Foam.ladderSum _ _ (lad y) t) := by
      rintro g x y lam mu hd hc rfl rfl rfl hst
      exact h₃ g mu hd hc s t hst
    have key := h₃' (uReverseGen g) ((g.dom KacMoody.leftDom).map letter)
      ((g.cod KacMoody.leftCod).map letter) (g.reg KacMoody.leftReg ∘ Fin.rev) (mu ∘ Fin.rev)
      ((wordAct_letter _ _).trans (congrArg (· ∘ Fin.rev) hd))
      ((wordAct_letter _ _).trans (congrArg (· ∘ Fin.rev) hc)) (dom_reverse g)
      (cod_reverse g) (reg_uReverseGen g) (hst.trans (uDegree_reverse g).symm)
    refine (mapEq_conj Φ (map_word _ _ _ hd s) (map_word _ _ _ hc t) (φ' := UdotSl.diagram
      ((uSign g : ℤ) • FreeAlgebra.ι ℤ ([], uReverseGen g, [])) _ _) ?_ _ _).trans ?_
    · rw [map₂_generator g hd hc hst]
      exact diagram_comp_eqToHom _ _ _
    · exact sign_conj hadd key (uSign g)

end Reverse

/-- The signs between the generators and those of the source, from the two ends. -/
theorem uSign_mul_sourceSign (front : Bool) (g : SlGen m) :
    uSign g * sourceSign front (uReverseGen g) = sourceSign (!front) g := by
  have key (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ) :
      cupSign i lam * ((bif front then 1 else -1) ^ ((lam ∘ Fin.rev) i.rev + 1) *
        slBubble ℤ m (lam ∘ Fin.rev) i.rev) =
      (bif !front then 1 else -1) ^ (lam i + 1) * slBubble ℤ m lam i := by
    rw [cupSign, Function.comp_apply, Fin.rev_rev]
    cases front
    · rw [mul_mul_mul_comm, inv_mul_cancel, mul_one, mul_right_comm, cond_false, Int.units_mul_self]
      simp
    · rw [cond_true, one_zpow, one_mul, inv_mul_cancel_right]
      rfl
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · cases front <;> rfl
  · cases front <;> by_cases h : i = j <;>
      simp [uSign, uReverseGen, sourceSign, h]
  · rfl
  · rfl
  · exact key i lam
  · exact key i lam

/-- The foams of a generator from the two ends. -/
theorem uSign_smul_sourceFoam (front : Bool) (g : SlGen m) (y : Option (Labels m)) :
    (uSign g : ℤ) • sourceFoam front (uReverseGen g) y = sourceFoam (!front) g y := by
  have hn (i : Fin (m - 1)) : nodeFrom front i.rev = nodeFrom (!front) i := by
    cases front
    exacts [rfl, Fin.rev_rev i]
  have hs (e : ℤˣ) (i : Fin (m - 1)) :
      ((e, nodeFrom front i.rev) : Step m) = (e, nodeFrom (!front) i) := by rw [hn]
  rw [sourceFoam, smul_smul, ← Units.val_mul, uSign_mul_sourceSign, sourceFoam]
  refine congrArg (_ • ·) ?_
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ <;>
    simp [uReverseGen, drawnFoam, hn, foamCell_create_congr (hs _ _),
      foamCell_annihilate_congr (hs _ _), foamCell_rungDot_congr (hs _ _)]

/-- A weight from the other end. -/
theorem weightFrom_rev (front : Bool) (lam : Fin (m - 1) → ℤ) :
    weightFrom front (lam ∘ Fin.rev) = weightFrom (!front) lam := by
  cases front
  exacts [rfl, comp_rev_rev lam]

/-- **The values of the foamation from the other end.** -/
theorem hasFoamationValues {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (h : HasFoamationValues front N Φ) :
    HasFoamationValues (!front) N ((onUdot m).toPseudofunctor.comp Φ) := by
  obtain ⟨hobj, hadd, himg⟩ := hasFoamationValues_iff.1 h
  refine hasFoamationValues_iff.2 ⟨fun lam => (hobj (lam ∘ Fin.rev)).trans (by rw [weightFrom_rev]),
    fun η θ => (congrArg Φ.map₂ (onUdot_map₂_add η θ)).trans (hadd _ _), ?_⟩
  have hl : (fun w => ladderOf front (w.map letter)) = ladderOf (m := m) (!front) := by
    funext w
    cases front <;> simp [letter, nodeFrom]
  have hg : (fun g => (uSign g : ℤ) • sourceFoam front (uReverseGen g) (ofWeight N
        (weightFrom front ((uReverseGen g).reg KacMoody.leftReg)))) = fun g : SlGen m =>
      sourceFoam (!front) g (ofWeight N (weightFrom (!front) (g.reg KacMoody.leftReg))) := by
    funext g
    rw [uSign_smul_sourceFoam, reg_uReverseGen, weightFrom_rev]
  exact hl ▸ hg ▸ reverse_hasImages hadd himg

end FurtherTheory.NodeReversal
